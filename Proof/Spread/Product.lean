module

public import Spread.Spectrum

/-! A product formula and its specialization to a Kloosterman square. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [System K]

lemma prod_kl {a b : K} (hab : a ≠ b) :
    kl a * kl b = ∑ t ∈ nz K, kl (a+b+a*t+b/t) := by
  have p (x : K) (hx : x ∈ nz K) :
      (∑ y ∈ nz K, c (x+a/x)*c (y+b/y)) =
        ∑ t ∈ nz K, c ((1+t)*x+(a+b/t)/x) := by
    have hn := mem_nz.mp hx
    rw [←scale_nz hn (fun y => c (x+a/x)*c (y+b/y))]
    refine sum_congr rfl fun t ht => ?_
    have h := mem_nz.mp ht
    rw [←c_add]
    congr 1
    field_simp
    ring
  unfold kl
  rw [sum_mul]
  simp_rw [mul_sum]
  change _ = ∑ t ∈ nz K, kl (a+b+a*t+b/t)
  trans ∑ x ∈ nz K, ∑ t ∈ nz K, c ((1+t)*x+(a+b/t)/x)
  · exact sum_congr rfl p
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  have hn := mem_nz.mp ht
  have e : ¬(1+t=0 ∧ a+b/t=0) := by
    rintro ⟨e,y⟩
    have h := add_iff.mp e
    rw [←h,div_one,add_iff] at y
    exact hab y
  rw [kl_any,ite_eq_right e,add_zero]
  congr 1
  field_simp
  ring

variable [Canonical K]
lemma doubleM_form {h : K} (h0 : h ≠ 0) :
    doubleM h = ∑ u ∈ nz K, kl (h+h^2*(u+1/u)) := by
  have p (x : K) (hx : x ∈ nz K) :
      (∑ y ∈ nz K, c (x+h/x+y+h^2/(x*y))) =
        ∑ u ∈ nz K, c (x+(h+h^2*(u+1/u))/x) := by
    have hn := mem_nz.mp hx
    have he := div_ne_zero (pow_ne_zero 2 h0) hn
    have d (u : K) (hu : u ∈ nz K) :
        c (x+(h+h^2*(u+1/u))/x) =
        c (x+h/x) * c ((h^2/x)*u+(h^2/x)/u) := by
      have ug := mem_nz.mp hu
      rw [←c_add]
      congr 1
      field_simp
      ring
    have e (y : K) :
        c (x+h/x+y+h^2/(x*y)) = c (x+h/x) * c (y+(h^2/x)/y) := by
      rw [←c_add,div_div,add_assoc]
    simp_rw [e,←mul_sum]
    rw [sum_congr rfl d,←mul_sum,kl_scaled he,←sq,kl_sq]
    rfl
  unfold doubleM kl
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl p


lemma product_square {k : K} (hk : k ∈ good K) :
    doubleM (k*(k+1)) = kl (k^3*(k+1))^2 := by
  have k0 := (mem_good.mp hk).1
  have k1 := (mem_good.mp (plus_good hk)).1
  have ha : k^3*(k+1) ≠ k*(k+1)^3 := by
    intro e
    have ee := congrArg (fun z => z/(k*(k+1))) e
    rw [show k^3*(k+1)/(k*(k+1)) = k^2 by field_simp,
      show k*(k+1)^3/(k*(k+1)) = (k+1)^2 by field_simp] at ee
    have g := sq_inj ee
    exact one_ne_zero (add_left_cancel (show k+1=k+0 by rw [add_zero];exact g.symm))
  rw [sq,←show kl (k^3*(k+1)) * kl (k*(k+1)^3) =
    kl (k^3*(k+1)) * kl (k^3*(k+1)) by rw [hz],
    prod_kl ha,←scale_nz (div_ne_zero k1 k0)
      (fun t => kl (k^3*(k+1)+k*(k+1)^3+k^3*(k+1)*t+k*(k+1)^3/t)),
      doubleM_form (mul_ne_zero k0 k1)]
  refine sum_congr rfl fun u hu => ?_
  have uh := mem_nz.mp hu
  congr 1
  field_simp
  bin_ring

lemma L_square {k : K} (hk : k ∈ good K) :
    doubleL (k*(k+1)) = kl (k^3*(k+1))^2 + dim K*(2*c (1:K)-1) := by
  have h0 := mul_ne_zero (mem_good.mp hk).1 (mem_good.mp (plus_good hk)).1
  have hc : c (k*(k+1)) = 1 := by rw [show k*(k+1)=k^2+k by ring,AS_char]
  have m := compare_spectra h0 hc
  rw [product_square hk] at m
  linarith

end Spread.NT
