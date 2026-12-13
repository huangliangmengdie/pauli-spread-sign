module

public import Spread.Variance
public import Mathlib.Tactic.LinearCombination

/-! Restriction of the characters along a field inclusion. No compatibility
of the chosen additive characters or phase conventions is required. -/
@[expose] public section
noncomputable section
namespace Spread.Restriction
open Finset
open scoped ComplexConjugate

variable {E K : Type} [Field E] [Field K] [Fintype E] [Fintype K]
    [System E] [System K] [DecidableEq E] [DecidableEq K]

theorem duality {f : E → ℝ} (h0 : f 0 = 1) (hf : ∀ i j, f (i+j) = f i * f j) :
    ∃ s : E, ∀ i, f i = c (s*i) := by
  have nz : ∃ s, walsh f s ≠ 0 := by
    by_contra! hb
    have h : ∑ s, walsh f s = dim E := by
      unfold walsh
      rw [sum_comm]
      simp only [←sum_mul, mul_comm _ (_ : E), c_sum,ite_mul_off,Fintype.sum_ite_eq',h0,mul_one]
    simp only [hb,sum_const_zero] at h
    exact dim_ne E h.symm
  obtain ⟨s,hs⟩ := nz
  refine ⟨s,fun i => ?_⟩
  have e := walsh_shift f i s
  have g : walsh (fun y => f (y+i)) s = walsh f s * f i := by
    simp only [walsh,hf,sum_mul,mul_assoc]
  rw [g,mul_comm (c _)] at e
  exact mul_left_cancel₀ hs e

variable (j : E →+* K)

def index (t : K) : E :=
  (duality (f:=fun i => c (t*j i)) (by simp)
    (fun a b => by simp only [map_add,mul_add,c_add])).choose

omit [Fintype K] [DecidableEq K] in
theorem restrict (t : K) (i : E) : c (t*j i) = c (index j t*i) :=
  (duality (f:=fun i => c (t*j i)) (by simp)
    (fun a b => by simp only [map_add,mul_add,c_add])).choose_spec i

def ratio (E K : Type) [Fintype E] [Fintype K] : ℝ := dim K / dim E

omit [DecidableEq E] [DecidableEq K] [System E] [System K] in
theorem ratio_pos (E K : Type) [Field E] [Field K] [Fintype E] [Fintype K] :
    0 < ratio E K := div_pos (dim_pos K) (dim_pos E)

lemma sum_index (f : E → ℝ) : ∑ t, f (index j t) = ratio E K * ∑ a, f a := by
  have e (t : K) :
      ∑ i, c (t*j i) * walsh f i = dim E * f (index j t) := by
    unfold walsh
    simp only [restrict,mul_sum]
    rw [sum_comm]
    have step (a : E) :
        (∑ i, c (index j t*i) * (c (i*a) * f a)) =
        if index j t = a then dim E * f a else 0 := by
      rw [←ite_mul_off,←c_pair,sum_mul]
      exact sum_congr rfl fun i _ => by rw [mul_comm i a,mul_assoc]
    simp_rw [step]
    simp
  have h : ∑ t, ∑ i, c (t*j i) * walsh f i = dim K * ∑ a, f a := by
    rw [sum_comm]
    have step (i : E) :
        ∑ t, c (t*j i) * walsh f i = if i = 0 then dim K * walsh f i else 0 := by
      rw [←sum_mul]
      simp_rw [mul_comm _ (j i),c_sum,map_eq_zero]
      exact ite_mul_off _ _ _
    simp_rw [step]
    simp [walsh]
  simp_rw [e,←mul_sum] at h
  apply mul_left_cancel₀ (dim_ne E)
  rw [h,ratio,←mul_assoc,mul_div_cancel₀ _ (dim_ne E)]

def lift (v : Vec E) : Vec K := Function.extend j v (fun _ => 0)

omit [Fintype E] [Fintype K] [System E] [System K] [DecidableEq E] [DecidableEq K] in
@[simp] theorem inside (v : Vec E) (x : E) : lift j v (j x) = v x :=
  j.injective.extend_apply _ _ x

omit [Fintype E] [Fintype K] [System E] [System K] [DecidableEq E] [DecidableEq K] in
theorem outside (v : Vec E) {x : K} (hx : x ∉ Set.range j) : lift j v x = 0 :=
  Function.extend_apply' _ _ _ hx

omit [System E] [System K] [DecidableEq E] [DecidableEq K] in
theorem unit {v : Vec E} (hv : UnitState v) : UnitState (lift j v) := by
  unfold UnitState weight at *
  rw [←hv]
  exact (Fintype.sum_of_injective j j.injective _ _
    (fun x hx => by simp [outside j v hx]) (fun i => by simp)).symm

omit [System E] [System K] [DecidableEq E] [DecidableEq K] in
lemma pairing (v : Vec E) (w : Vec K) :
    pair (lift j v) w = ∑ i, conj (v i) * w (j i) :=
  (Fintype.sum_of_injective j j.injective _ _
    (fun x hx => by simp [outside j v hx]) (fun i => by simp)).symm

omit [DecidableEq K] in
lemma ver (v : Vec E) (t : K) : r (lift j v) none t = r v none (index j t) := by
  rw [r,r,pairing,pair]
  simp only [vertical,restrict,inside]

omit [DecidableEq E] [DecidableEq K] [System E] in
lemma off (v : Vec E) (t : K) {x : K} (hx : x ∉ Set.range j) :
    r (lift j v) (some t) x = 0 := by
  have h (i : E) : j i + x ∉ Set.range j := by
    rintro ⟨a,ha⟩
    apply hx
    exact ⟨a-i, by rw [map_sub,ha,add_sub_cancel_left]⟩
  simp only [r,pairing,finite_row,outside j v (h _),mul_zero,sum_const_zero,Complex.zero_re]

def twist (t : K) (x : E) := q t (j x) * conj (q (index j t) x)

omit [Fintype K] [DecidableEq K] in
lemma twist_square (t : K) (x : E) : twist j t x ^ 2 = 1 := by
  rw [twist,mul_pow,←map_pow,q_sq,q_sq,Complex.conj_ofReal]
  rw [mul_assoc t,←map_mul,restrict,mul_assoc (index j t),←Complex.ofReal_mul,c_mul]
  rfl

omit [Fintype K] [DecidableEq K] in
lemma twist_mul (t : K) (x y : E) : twist j t (x+y) = twist j t x * twist j t y := by
  simp only [twist,map_add,q_add,map_mul,Complex.conj_ofReal]
  rw [mul_assoc t,←map_mul,restrict,mul_assoc (index j t)]
  have h : (c (index j t * (x*y)) : ℂ)^2 = 1 := by
    rw [←Complex.ofReal_pow,c_sq]; rfl
  linear_combination (q t (j x) * q t (j y) * conj (q (index j t) x) *
    conj (q (index j t) y)) * h

omit [DecidableEq K] in
lemma on (v : Vec E) (t : K) (x : E) :
    (r (lift j v) (some t) (j x) : ℂ) = twist j t x * r v (some (index j t)) x := by
  rw [←expect,←expect,pairing,pair,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [finite_row,finite_row,←map_add,inside,mul_assoc t,←map_mul,restrict,
    mul_assoc (index j t),twist]
  symm
  calc
    _ = (conj (q (index j t) x)*q (index j t) x) *
        (conj (v i)*(q t (j x)*c (index j t*(x*i))*v (i+x))) := by ring
    _ = _ := by rw [conj_q,one_mul]

end Spread.Restriction
