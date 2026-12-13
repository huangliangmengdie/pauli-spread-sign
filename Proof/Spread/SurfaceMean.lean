module

public import Spread.SurfaceSquare

/-! Total mass of the cubic fibres, and Frobenius symmetry. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [System K]

lemma surface_total_aux :
    ∑ m ∈ nz K, surface m =
      ∑ u ∈ good K, ∑ v ∈ good K, ∑ w ∈ good K, c (face u v w) := by
  unfold surface layer
  rw [sum_comm]
  refine sum_congr rfl fun u hu => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v hv => ?_
  rw [sum_comm]
  refine sum_congr rfl fun w hw => ?_
  rw [sum_ite_eq,ite_eq_left (mem_nz.mpr
    (mul_ne_zero (mul_ne_zero (phi_ne hu) (phi_ne hv)) (phi_ne hw)))]

variable [Canonical K]
lemma face_all (u v : K) :
    ∑ w, c (face u v w) = if v=u+1 then dim K else 0 := by
    unfold face
    simp only [c_add ((u+1)*(v+1)),←mul_sum]
    simp_rw [mul_comm _ (u+v+1),c_sum,show u+v+1=v+(u+1) by ring,add_iff]
    by_cases e : v=u+1
    · subst v
      rw [ite_eq_left rfl,add_twice,show (u+1)*u=u^2+u by ring,AS_char,one_mul]
    rw [ite_eq_right e,mul_zero]

lemma face_sum (u v : K) :
    ∑ w ∈ good K, c (face u v w) =
      (if v=u+1 then dim K else 0) - c ((u+1)*(v+1)) - c (u*v) := by
  have h := face_all u v
  have f0 : face u v 0=(u+1)*(v+1) := by simp [face]
  have f1 : face u v 1=u*v := by unfold face;bin_ring
  rw [split_good,f0,f1] at h
  linarith

omit [Canonical K] in
lemma good_cross : (∑ u ∈ good K, ∑ v ∈ good K, c (u*v)) =
    -(dim K-2) + 1 + c (1:K) := by
  have e (u : K) (hu : u ∈ good K) :
      (∑ v ∈ good K, c (u*v)) = -1 - c u := by
    have m := nz_orth u
    rw [ite_eq_right (mem_good.mp hu).1,split_one,mul_one] at m
    linarith
  rw [sum_congr rfl e,sum_sub_distrib,good_const,good_char]
  ring

theorem surface_total : ∑ m ∈ nz K, surface m = (dim K)^2 - 6 - 2*c (1:K) := by
  have e : (∑ u ∈ good K, ∑ v ∈ good K, c ((u+1)*(v+1))) =
      ∑ u ∈ good K, ∑ v ∈ good K, c (u*v) := by
    rw [shift_good (fun u => ∑ v ∈ good K, c (u*(v+1)))]
    exact sum_congr rfl fun u _ => shift_good (fun v => c (u*v))
  have p (u : K) (hu : u ∈ good K) :
      ∑ v ∈ good K, (if v=u+1 then dim K else 0) = dim K := by
    rw [sum_ite_eq',ite_eq_left (plus_good hu)]
  rw [surface_total_aux]
  simp only [face_sum,sum_sub_distrib]
  rw [sum_congr rfl p,good_const,e,good_cross]
  ring

lemma surface_sq {k : K} (hk : k ∈ good K) :
    surface (((k+1)/k)^2) = surface ((k+1)/k) := by
  have h : k^2 ∈ good K := by
    simpa [sq_eq_one_iff,CharTwo.neg_eq] using hk
  rw [div_pow,CharTwo.add_sq,one_pow,surface_square h,surface_square hk,
    show (k^2)^3*(k^2+1)=(k^3*(k+1))^2 by rw [mul_pow,CharTwo.add_sq,one_pow];ring,kl_sq]

end Spread.NT
