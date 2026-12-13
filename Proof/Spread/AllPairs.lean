module

public import Spread.Commutation
public import Spread.Fano

/-! A different positive extension valid for any number of qubits.
The row sum is replaced by a sum over all compatible Pauli pairs. -/
@[expose] public section
noncomputable section
namespace Spread
open Finset
variable {K : Type} [Field K] [Fintype K] [System K] [DecidableEq K]

def gTerm (v : Vec K) (a : Rows K) (x : K) := r v a x^2 * (1-r v a x^2)

/-- The contribution of the ordered pair A,B. The factor (1+sign)/2
is one for commuting pairs, zero for anticommuting ones. -/
def directed (v : Vec K) (a : Rows K) (x : K) (b : Rows K) (y : K) :=
  if a=b ∧ x=y then 0 else
   (1+commSign a x b y)/2 *
     (r v a x * r v b y * (pair (op a x v) (op b y v)).re -
       r v a x^2 * r v b y^2)

def atLabel (v : Vec K) (a : Rows K) (x : K) :=
  ∑ b, ∑ y, directed v a x b y

def allPairs (v : Vec K) := (∑ a, ∑ x, atLabel v a x) / 2

theorem incompatible (v : Vec K) {a b : Rows K} {x y : K}
    (h : commSign a x b y = -1) : directed v a x b y = 0 := by
  simp [directed,h]

theorem same_correction {v : Vec K} (hv : UnitState v) (a : Rows K) :
    ∑ x, ∑ y, directed v a x a y = 2 * correction (r v a) := by
  have e (x y : K) : directed v a x a y =
      r v a x * r v a y * r v a (x+y) - (r v a x)^2 * (r v a y)^2 -
        if x=y then r v a x^2 * (weight v-r v a x^2) else 0 := by
    by_cases h : x=y
    · subst y; simp [directed];ring
    simp [directed,h,hermitian,row_mul,expect]
  simp_rw [e]
  simp only [sum_sub_distrib,Fintype.sum_ite_eq,←mul_sum,←sum_mul,correction,
    variance,third,second,magic,show weight v=1 from hv]
  ring

lemma split_directed {v : Vec K} (hv : UnitState v)
    (a : Rows K) (x : K) (b : Rows K) (y : K) :
    directed v a x b y =
      r v a x * ((pair (op a x v) (op b y v)).re * r v b y) -
      (r v a x^2/2)*(r v b y^2) -
      (r v a x^2/2)*(commSign a x b y * r v b y^2) -
      (if a=b then if x=y then gTerm v a x else 0 else 0) := by
  have h : (if a=b then if x=y then gTerm v a x else 0 else 0) =
      (if a=b ∧ x=y then gTerm v a x else 0) := by rw [ite_and]
  rw [h]
  by_cases g : a=b ∧ x=y
  · obtain ⟨rfl,rfl⟩ := g
    simp [directed,op_weight,show weight v=1 from hv,gTerm]
    ring
  rw [directed,ite_eq_right g,ite_eq_right g]
  have q := congrArg (fun z => r v a x * r v b y * z) (comm_re v a x b y)
  linarith only [q]

/-- Strong local form. Fix any Pauli and sum over its compatible partners. -/
theorem local_pairs {v : Vec K} (hv : UnitState v) (a : Rows K) (x : K) :
    atLabel v a x = (dim K/2 - 1) * gTerm v a x := by
  have f := frame_action hv (op a x v)
  rw [hermitian,expect,Complex.ofReal_re] at f
  simp only [atLabel,split_directed hv,sum_sub_distrib,←mul_sum,f,pauli_square hv,
    signed_square hv,←ite_sum_zero,Fintype.sum_ite_eq,gTerm]
  ring

theorem local_squares {v : Vec K} (hv : UnitState v) (a : Rows K) (x : K) :
    dim K * atLabel v a x = (dim K - 2) * ∑ b, ∑ y, flow v b y a x^2 := by
  rw [local_pairs hv,gTerm]
  have h := magic_one hv a x
  rw [mul_left_comm, h]
  ring

theorem all_pairs_formula {v : Vec K} (hv : UnitState v) :
    4*allPairs v = (dim K-2)*G v := by
  simp only [allPairs,local_pairs hv,←mul_sum,gTerm,G,magic]
  ring

/-- The all-pairs sum equals the old sum when only within-row
contributions are retained. We keep the counting convention explicit. -/
theorem within_rows {v : Vec K} (hv : UnitState v) :
    (∑ a, ∑ x, ∑ y, directed v a x a y) / 2 = T v := by
  simp only [same_correction hv,←mul_sum,T]
  ring

theorem all_pairs_squares {v : Vec K} (hv : UnitState v) :
    2 * dim K * allPairs v =
      (dim K - 2) * ∑ a, ∑ x, ∑ b, ∑ y, flow v b y a x^2 := by
  have h := sum_congr (s₁:=(univ : Finset (Rows K))) rfl fun a _ =>
    sum_congr (s₁:=(univ : Finset K)) rfl fun x _ => local_squares hv a x
  simp only [←mul_sum] at h
  rw [allPairs,←h]; ring

theorem local_nonneg {v : Vec K} (hv : UnitState v) (a : Rows K) (x : K) :
    0 ≤ atLabel v a x := by
  have h : (2:ℝ) ≤ dim K := by
    unfold dim
    exact_mod_cast Fintype.one_lt_card (α:=K)
  apply nonneg_of_mul_nonneg_right _ (dim_pos K)
  rw [local_squares hv]
  exact mul_nonneg (sub_nonneg.mpr h) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

theorem all_pairs_nonneg {v : Vec K} (hv : UnitState v) : 0 ≤ allPairs v :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => local_nonneg hv _ _) (by norm_num)

end Spread
