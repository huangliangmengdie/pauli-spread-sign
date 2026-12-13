module

public import Spread.Helleseth

/-! Carlitz's two-dimensional Kloosterman identity in characteristic two.
The proof groups ordered pairs by their sum. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [System K] [Canonical K]

def kl2 (a : K) := ∑ x ∈ nz K, ∑ y ∈ nz K, c (x+y+a/(x*y))

lemma artin_kl {a : K} (ha : a ≠ 0) :
    (∑ u ∈ good K, c (a/(u^2+u))) = kl a - 1 := by
  have h := sum_artin (fun t => c (a/t))
  rw [split_good,split_zero (fun y => (1+c y)*c (a/y))] at h
  simp only [twice,zero_pow (by decide : 2 ≠ 0),one_pow,div_zero,c_zero,
    add_mul,one_mul,←c_add] at h
  rw [sum_add_distrib,div_nz ha c,nz_char] at h
  unfold kl
  linarith

def slice (a z : K) :=
  ∑ x ∈ nz K, if z=x then 0 else c (z+a/x+a/(z+x))

omit [Canonical K] in
lemma slice_sum (a : K) : kl a ^ 2 = ∑ z, slice a z := by
  simp only [sq,kl,sum_mul,mul_sum,slice]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [←shift x (fun z => if z=x then (0:ℝ) else c (z+a/x+a/(z+x)))]
  rw [split_zero (fun y => if y+x=x then (0:ℝ) else c (y+x+a/x+a/(y+x+x)))]
  simp only [zero_add,ite_true,add_twice]
  refine sum_congr rfl fun y hy => ?_
  have h : y+x ≠ x := mt add_eq_right.mp (mem_nz.mp hy)
  rw [ite_eq_right h,←c_add]
  congr 1
  ring

omit [Canonical K] in
lemma slice_zero (a : K) : slice a 0 = dim K-1 := by
  have e (x : K) (hx : x ∈ nz K) :
      (if 0=x then 0 else c (0+a/x+a/(0+x))) = 1 := by
    rw [ite_eq_right (Ne.symm (mem_nz.mp hx)),zero_add,zero_add,twice,c_zero]
  rw [slice,sum_congr rfl e,nz_const,mul_one]

lemma slice_nz {a z : K} (ha : a ≠ 0) (hz : z ≠ 0) :
    slice a z = c z * (kl (a/z)-1) := by
  rw [slice,←scale_nz hz (fun x => if z=x then 0 else c (z+a/x+a/(z+x))),
    split_one,mul_one,ite_eq_left rfl,zero_add,←artin_kl (div_ne_zero ha hz),mul_sum]
  refine sum_congr rfl fun u hu => ?_
  have u0 := (mem_good.mp hu).1
  have u1 := (mem_good.mp (plus_good hu)).1
  have h : z≠z*u := by
    intro e
    exact u1 (by rw [show u=1 from mul_left_cancel₀ hz (e.symm.trans (mul_one z).symm),
      twice])
  rw [ite_eq_right h,←c_add,show z+z*u=z*(u+1) by ring,
    show u^2+u=u*(u+1) by ring]
  congr 1
  field_simp
  bin_ring

/-- Exactly one factor q is subtracted in the identity. -/
theorem carlitz {a : K} (ha : a ≠ 0) : kl a ^ 2 - dim K = kl2 a := by
  rw [slice_sum,split_zero,slice_zero,sum_congr rfl (fun z hz => slice_nz ha (mem_nz.mp hz))]
  have e : kl2 a = ∑ z ∈ nz K, c z * kl (a/z) := by
    simp only [kl2,kl,mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [←c_add,div_div,add_assoc]
  rw [e]
  simp_rw [mul_sub,mul_one,sum_sub_distrib,nz_char]
  ring

end Spread.NT
