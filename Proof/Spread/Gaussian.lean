module

public import Spread.MUB
public import Spread.Fano

/-! Exact real and complex computations for the explicit witnesses.
We implement the ring operations on pairs of integers and prove that the
results agree with the definitions on complex vectors. -/
@[expose] public section
noncomputable section
namespace Spread.Eight.Exact
open F8 Finset
open scoped ComplexConjugate

abbrev GI := ℤ × ℤ
abbrev Word := F8 → GI
def eight {X : Type} (a b c d e f g h : X) : F8 → X
  | e0 => a | e1 => b | e2 => c | e3 => d
  | e4 => e | e5 => f | e6 => g | e7 => h

def nine {X : Type} (a b c d e f g h i : X) : Rows F8 → X
  | none => a | some t => eight b c d e f g h i t

def val (a : GI) : ℂ := ⟨a.1, a.2⟩
def prod (a b : GI) : GI := (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)
def bar (a : GI) : GI := (a.1,-a.2)
def signZ (x : F8) : ℤ := if parity x then -1 else 1
def unit4 : Fin 4 → GI := ![(1,0),(0,1),(-1,0),(0,-1)]

lemma val_prod (a b : GI) : val (prod a b) = val a * val b := by
  apply Complex.ext <;> simp [prod,val]
lemma val_bar (a : GI) : val (bar a) = conj (val a) := by
  apply Complex.ext <;> simp [bar,val]
lemma signZ_eq (x : F8) : (signZ x : ℝ) = c x := by
  change _ = paritySign (parity x)
  simp [paritySign,signZ,apply_ite Int.cast]
lemma unit4_val (x : Fin 4) : val (unit4 x) = root4 x := by
  fin_cases x <;> apply Complex.ext <;> norm_num [val,unit4,root4]

def phaseZ (a : Rows F8) (x : F8) := match a with
  | none => ((1,0) : GI)
  | some t => unit4 (exponent t x)
lemma phaseZ_val (a : Rows F8) (x : F8) : val (phaseZ a x) = phase a x := by
  cases a with
  | none => apply Complex.ext <;> simp [val,phaseZ,phase]
  | some t => exact unit4_val (exponent t x)

def opZ (w : Word) (a : Rows F8) (x i : F8) :=
  prod (prod (phaseZ a x) (signZ (freq a x*i),0)) (w (i + disp a x))

def unpack (w : Word) : State := fun i => val (w i)
lemma opZ_val (w : Word) (a : Rows F8) (x i : F8) :
    val (opZ w a x i) = op a x (unpack w) i := by
  have h (y) : val (signZ y,0) = (c y : ℂ) := by
    apply Complex.ext <;> simp [val,signZ_eq]
  rw [opZ,val_prod,val_prod,phaseZ_val,h]
  rfl

def sum8 (f : F8 → ℤ) := f e0 + f e1 + f e2 + f e3 + f e4 + f e5 + f e6 + f e7

lemma sum8_eq (f : F8 → ℤ) : (sum8 f : ℝ) = ∑ i, (f i : ℝ) := by
  rw [sum_all]; simp [sum8]

def raw (w : Word) (a : Rows F8) (x : F8) : ℤ :=
  sum8 fun i => (prod (bar (w i)) (opZ w a x i)).1

lemma raw_eq (w : Word) (a : Rows F8) (x : F8) : (raw w a x : ℝ) = r (unpack w) a x := by
  rw [raw,sum8_eq,r,pair,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  change (val (prod (bar (w i)) (opZ w a x i))).re = _
  rw [val_prod,val_bar,opZ_val];rfl

def state (w : Word) (n : ℝ) : State := fun i => val (w i) / Real.sqrt n

lemma state_r (w : Word) {n : ℝ} (hn : 0 ≤ n) (a : Rows F8) (x : F8) :
    r (state w n) a x = (raw w a x : ℝ)/n := by
  rw [raw_eq]
  have e : pair (state w n) (op a x (state w n)) =
      pair (unpack w) (op a x (unpack w)) / (n : ℂ) := by
    rw [pair,pair,sum_div]
    refine sum_congr rfl fun i _ => ?_
    simp only [op,state,unpack,map_div₀,Complex.conj_ofReal]
    rw [←mul_div_assoc (phase a x * _),div_mul_div_comm,←sq,←Complex.ofReal_pow,Real.sq_sqrt hn]
  rw [r,e,Complex.div_ofReal_re]
  rfl

lemma state_unit (w : Word) {n : ℝ} (hn : 0 < n)
    (h : (raw w none 0 : ℝ) = n) : UnitState (state w n) := by
  unfold UnitState
  rw [← r_zero _ none,state_r _ hn.le,h,div_self hn.ne']

def coeffs (w : Word) (a : Rows F8) (i : F8) :=
  sum8 (fun x => signZ (i*x) * raw w a x)

lemma state_prob (w : Word) {n : ℝ} (hn : 0 < n) (a : Rows F8) (i : F8) :
    prob (state w n) a i = (coeffs w a i:ℝ) / (8*n) := by
  have h := inverse (state w n) a i
  rw [dimension,walsh] at h
  simp only [state_r _ hn.le,←mul_div_assoc,←sum_div] at h
  rw [coeffs,sum8_eq]
  simp only [Int.cast_mul,signZ_eq]
  rw [mul_comm (8:ℝ),←div_div,h]
  ring

end Spread.Eight.Exact
