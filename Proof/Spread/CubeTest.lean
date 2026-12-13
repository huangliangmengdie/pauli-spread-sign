module

public import Spread.Jacobi
public import Spread.EvenGap

/-! Testing a nonnegative combination of characters on the cube
subgroup and against a translated cubic character. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset
open scoped ComplexConjugate

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {θ : MC K}

lemma cube_average (ht : orderOf θ = 3) (w : MC K → ℝ) :
    3*(∑ m, synth w m * (cube θ m:ℂ)) =
      (N K:ℂ) * ((w 1:ℂ)+w θ+w θ⁻¹) := by
  have e (ρ : MC K) :
      (∑ m, conj (ρ m)*(w ρ:ℂ) * (cube θ m:ℂ)) = avgChar θ ρ * w ρ := by
    simp only [avgChar,sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  simp only [synth,sum_mul]
  rw [sum_comm]
  simp only [e,mul_sum,←mul_assoc,avg_eval ht,add_mul,sum_add_distrib,ite_mul_off,
    Fintype.sum_ite_eq]
  ring

lemma cube_average_real (ht : orderOf θ = 3) {w : MC K → ℝ} {Y : K → ℝ}
    (he : ∀ m, synth w m = (Y m:ℂ)) :
    (∑ m, Y m * cube θ m) = N K/3*(w 1+w θ+w θ⁻¹) := by
  have h := cube_average ht w
  simp only [he,←Complex.ofReal_mul,←Complex.ofReal_sum,←Complex.ofReal_add] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_ofNat]
  rw [Complex.ofReal_mul] at h
  linear_combination h/3

variable [System K]
omit [DecidableEq K] in
lemma translated_upper (ht : orderOf θ = 3) {w : MC K → ℝ} {Y : K → ℝ}
    (he : ∀ m, synth w m = (Y m:ℂ)) (hn : ∀ ρ, 0 ≤ w ρ) :
    (∑ m, Y m*cube θ m*(θ (m+1)).re) ≤ Real.sqrt (dim K)*Y 1 := by
  have e (ρ : MC K) :
      (∑ m, conj (ρ m)*(w ρ:ℂ) * (cube θ m:ℂ) * θ (m+1)) = adjChar θ ρ * w ρ := by
    simp only [adjChar,sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  have h : (∑ m, synth w m * (cube θ m:ℂ) * θ (m+1)) =
      ∑ ρ, adjChar θ ρ * w ρ := by
    simp only [synth,sum_mul];rw [sum_comm];simp only [e]
  simp only [he] at h
  have p := congrArg Complex.re h
  simp only [Complex.re_sum,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,zero_mul,sub_zero,zero_add] at p
  have a := he 1
  rw [synth_one] at a
  rw [p,←Complex.ofReal_injective a,mul_sum]
  exact sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_right (adj_bound ht ρ) (hn ρ)

def supplement (ρ : MC K) :=
  (if ρ=1 then raised (dim K) else 0) + gain (dim K)*splitW ρ

def Y (m : K) :=
  if m=0 then (0:ℝ) else if m=1 then artificial (dim K) else bend ((m+1)⁻¹)^2

lemma phi_shift {k : K} (hk : k ∈ good K) : phi k + 1 = k⁻¹ := by
  have h := (mem_good.mp hk).1
  unfold phi;field_simp;bin_ring

lemma Y_phi {k : K} (hk : k ∈ good K) : Y (phi k) = bend k^2 := by
  rw [Y,ite_eq_right (phi_ne hk),ite_eq_right (Ne.symm (phi_not_one hk)),phi_shift hk,inv_inv]

lemma supplement_pos (hq : 1024 ≤ dim K) (hs : NonnegativeS K) (ρ : MC K) :
    0 ≤ supplement ρ := by
  have h := dim_pos K
  have hw := hs ρ
  have b : 0 ≤ gain (dim K) := by unfold gain;positivity
  exact add_nonneg (ite_nonneg (raised_pos hq) le_rfl) (mul_nonneg b hw)

omit [DecidableEq K] in
lemma supplement_synth {m : K} (hm : m ≠ 0) :
    synth supplement m =
      (raised (dim K):ℂ) + (gain (dim K):ℂ) * synth splitW m := by
  unfold synth supplement
  simp only [Complex.ofReal_add,Complex.ofReal_mul,apply_ite Complex.ofReal,
    Complex.ofReal_zero,mul_add,mul_ite,mul_zero,sum_add_distrib,Fintype.sum_ite_eq',
    MulChar.one_apply (isUnit_iff_ne_zero.mpr hm),map_one,one_mul,mul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun _ _ => by ring)

variable [Canonical K]

lemma Y_synth (hq : 1024 ≤ dim K) (hc : c (1:K) = 1) (m : K) :
    synth supplement m = (Y m:ℂ) := by
  by_cases h : m=0
  · subst m
    rw [synth_nonunit _ (by simp : ¬IsUnit (0:K)),Y,ite_eq_left rfl,Complex.ofReal_zero]
  by_cases h1 : m=1
  · subst m
    rw [supplement_synth one_ne_zero,synth_one,split_mean,hc,Y,ite_eq_right one_ne_zero,
      ite_eq_left rfl,←Complex.ofReal_mul,←Complex.ofReal_add,artificial_eq hq]
  have hk : (m+1)⁻¹ ∈ good K := by simp [h,h1]
  have e : m = phi ((m+1)⁻¹) := by
    rw [phi]
    have p : m+1 ≠ 0 := by simpa using h1
    field_simp;bin_ring
  rw [e,supplement_synth (phi_ne hk),split_value hk,hc,Y_phi hk,X_plus hk,
    ←Complex.ofReal_mul,←Complex.ofReal_add]
  congr 1
  have a := N_ne K
  have b := dim_ne K
  unfold raised gain N at *
  field_simp;ring

end Spread.NT
