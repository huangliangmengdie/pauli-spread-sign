module

public import Spread.Helleseth

/-! Two transforms in the trace-zero parameter h. Both reduce to sums
over the same punctured affine line. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [System K]

def specL (w : K) : ℝ :=
  ∑ x ∈ nz K, if 1+w*x=0 then 0 else c (x+(1+x^2)/(1+w*x))
def specM (w : K) : ℝ :=
  ∑ x ∈ nz K, if 1+w*x=0 then 0 else c (x+x/(1+w*x)^2)

omit [System K] in
lemma change_nz {x : K} (hx : x ≠ 0) (f : K → ℝ) :
    (∑ t ∈ nz K, f t) = ∑ w : K, if 1+w*x=0 then 0 else f (1+w*x) := by
  let g (t : K) := if t=0 then 0 else f t
  calc
    _ = ∑ t, g t := by
      rw [split_zero,show g 0 = 0 by simp [g],zero_add]
      exact sum_congr rfl fun t ht => (ite_eq_right (mem_nz.mp ht)).symm
    _ = _ := by
      rw [←shift 1 g,←scale hx (fun y => g (y+1))]
      refine sum_congr rfl fun w _ => ?_
      change g (x*w+1) = g (1+w*x)
      rw [add_comm,mul_comm x w]

lemma change_good {w : K} (hw : w ≠ 0) (f : K → K → ℝ) :
    (∑ x ∈ nz K, if 1+w*x=0 then 0 else f x (1+w*x)) =
      ∑ t ∈ good K, f ((t+1)/w) t := by
  have e := change_nz hw (fun t => f ((t+1)/w) t)
  rw [split_one] at e
  have g (x : K) : f ((1+x*w+1)/w) (1+x*w) = f x (1+w*x) := by
    rw [add_comm 1,add_twice,mul_div_cancel_right₀ _ hw,mul_comm x w,add_comm _ 1]
  simp_rw [g] at e
  rw [split_zero (fun x => if 1+x*w=0 then 0 else f x (1+w*x))] at e
  simp only [zero_mul,mul_zero,add_zero,twice,zero_div,ite_eq_right one_ne_zero] at e
  replace e := add_left_cancel e
  rw [e]
  exact sum_congr rfl fun x _ => by rw [mul_comm x w]

def doubleL (h : K) :=
  ∑ r ∈ nz K, ∑ y ∈ nz K, c (h*r+1/r+y+h*(r+1/r)/y)
def doubleM (h : K) :=
  ∑ x ∈ nz K, ∑ y ∈ nz K, c (x+h/x+y+h^2/(x*y))

lemma singleL {h : K} (hh : h ≠ 0) {x : K} (hx : x ≠ 0) :
    (∑ y ∈ nz K, c (h*x⁻¹+1/x⁻¹+y+h*(x⁻¹+1/x⁻¹)/y)) =
      ∑ w, c (h*w) * (if 1+w*x=0 then 0 else c (x+(1+x^2)/(1+w*x))) := by
  by_cases e : x=1
  · subst x
    have a (w : K) : c (h*w) * (if 1+w*1=0 then 0 else c (1+(1+1^2)/(1+w*1))) =
        c (h*w)*c (1:K) - if w=1 then c h*c (1:K) else 0 := by
      by_cases hw : w = 1
      · simp [hw]
      simp [hw,Ne.symm hw]
    simp_rw [a]
    rw [sum_sub_distrib,←sum_mul,c_sum,ite_eq_right hh,Fintype.sum_ite_eq']
    simp only [inv_one,div_one,mul_one,twice,mul_zero,zero_div,add_zero,c_add,←mul_sum,nz_char]
    ring
  have hn : 1+x^2 ≠ 0 := by
    rw [ne_eq,add_iff,eq_comm,sq_eq_one_iff,CharTwo.neg_eq,or_self]
    exact e
  rw [←div_nz hn (fun y => c (h*x⁻¹+1/x⁻¹+y+h*(x⁻¹+1/x⁻¹)/y)),change_nz hx]
  refine sum_congr rfl fun w _ => ?_
  by_cases t : 1+w*x=0
  · simp [t]
  rw [ite_eq_right t,ite_eq_right t,←c_add]
  congr 1
  field_simp
  bin_ring

theorem expandL {h : K} (hh : h ≠ 0) :
    doubleL h = ∑ w, c (h*w) * specL w := by
  rw [doubleL,←inv_nz (fun r => ∑ y ∈ nz K, c (h*r+1/r+y+h*(r+1/r)/y))]
  simp only [specL,mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun x hx => singleL hh (mem_nz.mp hx)

variable [Canonical K]
lemma singleM (h : K) {x : K} (hx : x ≠ 0) :
    (∑ y ∈ nz K, c (x+h/x+y+h^2/(x*y))) =
      ∑ w, c (h*w) * (if 1+w*x=0 then 0 else c (x+x/(1+w*x)^2)) := by
  rw [←div_nz hx (fun y => c (x+h/x+y+h^2/(x*y))),
    ←sq_nz (fun t => c (x+h/x+x/t+h^2/(x*(x/t)))),change_nz hx]
  refine sum_congr rfl fun w _ => ?_
  by_cases t : 1+w*x=0
  · simp [t]
  rw [ite_eq_right t,ite_eq_right t,←c_add,
    show h^2/(x*(x/(1+w*x)^2)) = (h*(1+w*x)/x)^2 by field_simp,
    c_add,frob,←c_add]
  congr 1
  field_simp
  bin_ring

theorem expandM (h : K) : doubleM h = ∑ w, c (h*w) * specM w := by
  simp only [specM,mul_sum,doubleM]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun x hx => singleM h (mem_nz.mp hx)

end Spread.NT
