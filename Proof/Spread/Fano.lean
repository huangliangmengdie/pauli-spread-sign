module

public import Spread.Four
public import Spread.Eight

/-! Reconcile the moment form with the original signed correction.
All nonzero indices within a row are additive characters. -/
@[expose] public section
noncomputable section
namespace Spread
open Finset

def line (a b c : ℝ) := 3*a*b*c - (a^2*b^2+b^2*c^2+c^2*a^2)

section General
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [System K]

/-- The ordered form has six terms per unordered nonzero line. -/
lemma ordered_lines (f : RealVec K) (h : f 0 = 1) :
    2*correction f =
      ∑ x, ∑ y, if x=y ∨ x=0 ∨ y=0 then 0 else
        f x * f y * f (x+y) - (f x)^2 * (f y)^2 := by
  let t (x y : K) := f x * f y * f (x+y) - (f x)^2 * (f y)^2
  have e (x y : K) : (if x=y ∨ x=0 ∨ y=0 then 0 else t x y) =
      t x y - if x=y then f x ^ 2 * (1 - f x ^ 2) else 0 := by
    by_cases a : x=y
    · subst y; simp [t,h]; ring
    by_cases b : x=0
    · subst x; simp [t,h,a]; ring
    by_cases d : y=0
    · subst y; simp [t,h,a]; ring
    simp [a,b,d]
  conv_rhs =>
    change ∑ x, ∑ y, if x=y ∨ x=0 ∨ y=0 then 0 else t x y
    simp only [e,sum_sub_distrib,Fintype.sum_ite_eq]
  unfold t correction variance third second magic
  simp only [sum_sub_distrib,←mul_sum,←sum_mul]
  ring
end General

namespace Four
open F4
lemma row_line (f : RealVec F4) (h : f 0 = 1) :
    correction f = line (f e1) (f e2) (f e3) := by
  change f e0 = 1 at h
  simp only [correction,variance,third,second,magic,sum_all,line,
    show ∀ a b : F4, a + b = F4.plus a b from fun _ _ => rfl, F4.plus,h]
  ring
end Four

namespace Eight
open F8

def fano (f : RealVec F8) :=
  line (f e1) (f e2) (f e3) + line (f e1) (f e4) (f e5) +
  line (f e1) (f e6) (f e7) + line (f e2) (f e4) (f e6) +
  line (f e2) (f e5) (f e7) + line (f e3) (f e4) (f e7) +
  line (f e3) (f e5) (f e6)

set_option maxHeartbeats 1400000 in
theorem row_lines (f : RealVec F8) (h : f 0 = 1) : correction f = fano f := by
  change f e0 = 1 at h
  simp only [correction,variance,third,second,magic,sum_all,fano,line,
    show ∀ a b : F8, a + b = F8.plus a b from fun _ _ => rfl, F8.plus,h]
  ring

theorem all_lines {v : State} (hv : UnitState v) : T v = ∑ b, fano (r v b) :=
  sum_congr rfl fun b _ => row_lines _ ((r_zero v b).trans hv)

theorem fano_certificate {v : State} (hv : UnitState v) :
    24 * ((∑ b, fano (r v b)) +
      (∑ b, ∑ x, (r v b x)^2 * (1 - (r v b x)^2))/4) = squares189 v := by
  rw [←all_lines hv]
  exact certificate hv

end Eight
end Spread
