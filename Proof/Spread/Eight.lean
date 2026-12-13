module

public import Spread.Transform
public import Spread.F8

/-! The corrected identity for the nine Pauli bases of three qubits.
There are three squares for each of 9 × 7 nontrivial labels. -/
@[expose] public section
noncomputable section
namespace Spread.Eight
open F8 Finset

abbrev State := Vec F8
abbrev Block := F8 → F8 → ℝ

lemma live1 : active e1 := by rfl
lemma live3 : active e3 := by rfl
lemma live5 : active e5 := by rfl
lemma live7 : active e7 := by rfl
lemma off0 : ¬active e0 := by change ¬(1:ℝ) = -1; norm_num
lemma off2 : ¬active e2 := by change ¬(1:ℝ) = -1; norm_num
lemma off4 : ¬active e4 := by change ¬(1:ℝ) = -1; norm_num
lemma off6 : ¬active e6 := by change ¬(1:ℝ) = -1; norm_num

lemma trim {M : Type} [AddCommMonoid M] {f : F8 → M} (h : ∀ i, ¬active i → f i = 0) :
    ∑ i, f i = f e1 + f e3 + f e5 + f e7 := by
  rw [sum_all,h _ off0,h _ off2,h _ off4,h _ off6]
  simp

lemma test4 (v : State) (a b : F8) :
    test v a b = c (b/a*e1) * table v a e1 + c (b/a*e3) * table v a e3 +
      c (b/a*e5) * table v a e5 + c (b/a*e7) * table v a e7 := by
  exact trim (f:=fun y => c (b/a*y) * table v a y)
    (fun i h => by rw [table_right v h,mul_zero])

def discrepancy (M : Block) := 3*M e1 e1 - (M e3 e3 + M e5 e5 + M e7 e7)
def imbalance (M : Block) := M e1 e3 + M e1 e5 + M e1 e7 - (M e3 e5 + M e3 e7 + M e5 e7)
def defect (M : Block) := discrepancy M - 18*imbalance M

/- Two cyclic sums of the switch identity. The six signs are calculated
with the actual addition and multiplication tables of F8. -/
set_option maxHeartbeats 1200000 in
theorem split_balance (v : State) : discrepancy (table v) = 0 ∧ imbalance (table v) = 0 := by
  have a := switch v live1 live3
  have b := switch v live1 live5
  have c' := switch v live1 live7
  have d := switch v live3 live5
  have e := switch v live5 live7
  have f := switch v live7 live3
  simp only [test4,table_symm v e3 e1,table_symm v e5 e1,table_symm v e7 e1,
    table_symm v e5 e3,table_symm v e7 e3,table_symm v e7 e5] at a b c' d e f
  let m := table v
  change (-1)*m e1 e1+(-1)*m e1 e3+1*m e1 e5+1*m e1 e7 =
    1*m e1 e3+(-1)*m e3 e3+(-1)*m e3 e5+1*m e3 e7 at a
  change (-1)*m e1 e1+1*m e1 e3+(-1)*m e1 e5+1*m e1 e7 =
    1*m e1 e5+1*m e3 e5+(-1)*m e5 e5+(-1)*m e5 e7 at b
  change (-1)*m e1 e1+1*m e1 e3+1*m e1 e5+(-1)*m e1 e7 =
    1*m e1 e7+(-1)*m e3 e7+1*m e5 e7+(-1)*m e7 e7 at c'
  change (-1)*m e1 e3+(-1)*m e3 e3+1*m e3 e5+1*m e3 e7 =
    1*m e1 e5+(-1)*m e3 e5+(-1)*m e5 e5+1*m e5 e7 at d
  change (-1)*m e1 e5+1*m e3 e5+(-1)*m e5 e5+1*m e5 e7 =
    1*m e1 e7+1*m e3 e7+(-1)*m e5 e7+(-1)*m e7 e7 at e
  change (-1)*m e1 e7+1*m e3 e7+1*m e5 e7+(-1)*m e7 e7 =
    1*m e1 e3+(-1)*m e3 e3+1*m e3 e5+(-1)*m e3 e7 at f
  change discrepancy m = 0 ∧ imbalance m = 0
  unfold discrepancy imbalance
  constructor <;> linarith only [a,b,c',d,e,f]

theorem balance (v : State) : defect (table v) = 0 := by
  rw [defect,(split_balance v).1,(split_balance v).2]; ring

def three (M : Block) :=
  (M e3 e3 + 3*M e1 e5)^2 +
  (M e5 e5 + 3*M e1 e7)^2 +
  (M e7 e7 + 3*M e1 e3)^2

def diagonal (M : Block) := M e1 e1^2 + M e3 e3^2 + M e5 e5^2 + M e7 e7^2
def first (M : Block) := M e1 e3^2 + M e1 e5^2 + M e1 e7^2
def other (M : Block) := M e3 e5^2 + M e3 e7^2 + M e5 e7^2

lemma plain8 (v : State) (k : F8) (M : Block := tile v k) (e : M = tile v k := by rfl) :
    plain M = diagonal M + 2*first M + 2*other M := by
  subst M
  have h (x : F8) : (∑ y, tile v k x y ^ 2) =
      tile v k x e1^2 + tile v k x e3^2 + tile v k x e5^2 + tile v k x e7^2 := by
    apply trim
    exact fun i hi => by simp [tile_vanish v hi]
  have f (i : F8) (hi : ¬active i) : ∑ y, tile v k i y ^ 2 = 0 := by
    apply sum_eq_zero
    exact fun y _ => by rw [tile_symm,tile_vanish v hi];norm_num
  rw [plain,trim f]
  simp only [h,diagonal,first,other,tile_symm v k e3 e1,tile_symm v k e5 e1,
    tile_symm v k e7 e1,tile_symm v k e5 e3,tile_symm v k e7 e3,tile_symm v k e7 e5]
  ring

def group (M : Block) (w : F8) := ∑ a, M a (w/a)

lemma group4 (v : State) (k w : F8) :
    group (tile v k) w = tile v k e1 (w/e1) + tile v k e3 (w/e3) +
      tile v k e5 (w/e5) + tile v k e7 (w/e7) := by
  apply trim
  intro i hi
  rw [tile_symm,tile_vanish v hi]

def expanded (M : Block) :=
    (M e1 e1)^2 + (2*M e3 e7)^2 + (2*M e1 e3+M e7 e7)^2 +
    (2*M e3 e5)^2 + (2*M e1 e5+M e3 e3)^2 + (2*M e5 e7)^2 +
    (2*M e1 e7+M e5 e5)^2

set_option maxHeartbeats 1400000 in
lemma folded8 (v : State) (k : F8) : folded (tile v k) = expanded (tile v k) := by
  let m := tile v k
  change (∑ w, (group m w)^2) = _
  rw [sum_all]
  simp only [m,group4]
  simp only [show e0/e1=e0 by rfl, show e0/e3=e0 by rfl, show e0/e5=e0 by rfl, show e0/e7=e0 by rfl,
    show e1/e1=e1 by rfl, show e1/e3=e6 by rfl, show e1/e5=e2 by rfl, show e1/e7=e4 by rfl,
    show e2/e1=e2 by rfl, show e2/e3=e7 by rfl, show e2/e5=e4 by rfl, show e2/e7=e3 by rfl,
    show e3/e1=e3 by rfl, show e3/e3=e1 by rfl, show e3/e5=e6 by rfl, show e3/e7=e7 by rfl,
    show e4/e1=e4 by rfl, show e4/e3=e5 by rfl, show e4/e5=e3 by rfl, show e4/e7=e6 by rfl,
    show e5/e1=e5 by rfl, show e5/e3=e3 by rfl, show e5/e5=e1 by rfl, show e5/e7=e2 by rfl,
    show e6/e1=e6 by rfl, show e6/e3=e2 by rfl, show e6/e5=e7 by rfl, show e6/e7=e5 by rfl,
    show e7/e1=e7 by rfl, show e7/e3=e4 by rfl, show e7/e5=e5 by rfl, show e7/e7=e1 by rfl]
  simp only [tile_vanish v off0,tile_vanish v off2,tile_vanish v off4,tile_vanish v off6,
    tile_symm v k e3 e1,tile_symm v k e5 e1,tile_symm v k e7 e1,tile_symm v k e5 e3,
    tile_symm v k e7 e3,tile_symm v k e7 e5,expanded]
  ring

lemma tile_identity (v : State) (k : F8) :
    3*(2*folded (tile v k) - plain (tile v k)) - 4*three (tile v k) =
    defect (fun a b => tile v k a b ^ 2) := by
  rw [plain8 v k,folded8]
  unfold three expanded diagonal first other defect discrepancy imbalance
  ring

theorem anchor_identity (v : State) :
    3*(2*(∑ k, folded (tile v k)) - ∑ k, plain (tile v k)) =
    4*∑ k, three (tile v k) := by
  have h := sum_congr (s₁ := (univ : Finset F8)) rfl (fun k _ => tile_identity v k)
  simp only [sum_sub_distrib,←mul_sum,defect,discrepancy,imbalance,sum_add_distrib] at h
  have g := balance v
  unfold defect discrepancy imbalance table at g
  linarith only [h,g]

/-- 63 nonzero Pauli labels times three squares. On k=0 the tile vanishes. -/
def squares189 (v : State) :=
  ∑ b, ∑ k ∈ univ.erase (0:F8), three (tile (chart v b) k)

theorem squares189_all (v : State) :
    squares189 v = ∑ b, ∑ k, three (tile (chart v b) k) := by
  refine sum_congr rfl fun b _ => ?_
  simp [three]

theorem certificate {v : State} (hv : UnitState v) :
    24 * (T v + G v / 4) = squares189 v := by
  have d := D_formula hv
  have g := G_formula hv
  rw [dimension] at d g
  have h := sum_congr (s₁ := (univ : Finset (Rows F8))) rfl
    (fun b _ => anchor_identity (chart v b))
  simp only [sum_sub_distrib,←mul_sum] at h
  rw [squares189_all]
  linarith only [h,g,d,correction_eq v]

theorem nonnegative (v : State) : 0 ≤ squares189 v := by
  unfold squares189
  refine sum_nonneg fun b _ => sum_nonneg fun k _ => ?_
  unfold three
  positivity

theorem variance_bound {v : State} (hv : UnitState v) : G v ≤ 2 * D v := by
  linarith only [certificate hv,nonnegative v,correction_eq v]

end Spread.Eight
