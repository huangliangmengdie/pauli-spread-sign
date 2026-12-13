module

public import Spread.Auto

/-! The autocorrelation at every nonsingular lag is a shifted value of
the very same Fourier transform. This makes the fourth moment independent
of the order of the nontrivial multiplicative character. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset
open scoped ComplexConjugate
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [System K] {ρ : MC K}

lemma ac_zero (ρ : MC K) : ac (g ρ) 0 = (N K:ℂ)-1 := by
  simp only [ac,add_zero,Complex.mul_conj,←Complex.ofReal_sum,g_energy]
  simp

lemma ac_one (hρ : ρ ≠ 1) : ac (g ρ) 1 = -1 := by
  simp only [ac,g_flip,starRingEnd_self_apply,g_dot hρ]

omit [System K] [Fintype K] [DecidableEq K] in
lemma quotient_ratio {l : K} (hl : l ≠ 0) (x : K) :
    phi x * (phi (x+l))⁻¹ = phi (x*(x+l+1)/l) := by
  unfold phi
  rw [inv_div]
  by_cases e : x=0
  · subst x; simp
  by_cases a : x+l+1=0
  · simp [a]
  field_simp
  ring

variable [Canonical K]

lemma ac_value (hρ : ρ ≠ 1) {l : K} (hl : l ∈ good K) :
    ac (g ρ) l = fourier (g ρ) (l/(l+1)^2) - 1 := by
  have l0 := (mem_good.mp hl).1
  have l1 := (mem_good.mp (plus_good hl)).1
  let h := l/(l+1)^2
  have h0 : h ≠ 0 := div_ne_zero l0 (pow_ne_zero 2 l1)
  have t (y : K) :
      g ρ ((l+1)*y)*conj (g ρ ((l+1)*y+l)) = g ρ ((y^2+y)/h) := by
    simp only [g,bar_rho,←map_mul,quotient_ratio l0]
    rw [show (l+1)*y*((l+1)*y+l+1)/l=(y^2+y)/h by unfold h;field_simp;ring]
  rw [ac,←scale l1 (fun u => g ρ u*conj (g ρ (u+l)))]
  simp_rw [t]
  rw [sum_artinC (fun z => g ρ (z/h)),←scale h0 (fun z => (1+(c z:ℂ))*g ρ (z/h))]
  simp only [mul_div_cancel_left₀ _ h0,add_mul,one_mul,sum_add_distrib,g_sum hρ]
  change -1+fourier (g ρ) h = fourier (g ρ) h - 1
  ring

omit [DecidableEq K] [Canonical K] in
lemma norm_shift (ρ : MC K) (z : K) :
    (1+(c z:ℂ))*(Complex.normSq (fourier (g ρ) z - 1):ℂ) =
      (Complex.normSq (fourier (g ρ) z):ℂ) + fourier (g ρ) z * fourier (g ρ) z
      - 2*fourier (g ρ) z - 2*conj (fourier (g ρ) z) + (1+(c z:ℂ)) := by
  rw [Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_conj_mul_self,map_sub,map_one,
    Fbar,mul_one]
  rcases sign z with h|h <;> rw [h] <;> push_cast <;> ring

omit [Canonical K] in
lemma spectral_energy (hρ : ρ ≠ 1) :
    (∑ z, (1+(c z:ℂ))* (Complex.normSq (fourier (g ρ) z - 1):ℂ)) =
      ((dim K*(N K-1):ℝ):ℂ) := by
  simp only [norm_shift,sum_add_distrib,sum_sub_distrib,←mul_sum,←map_sum]
  simp only [←Complex.ofReal_sum,parseval,g_energy,Fsquare hρ,Fsum,c_cancel,map_zero,
    sum_const,card_univ,nsmul_eq_mul,mul_one]
  unfold dim
  push_cast
  ring

lemma auto_energy (hρ : ρ ≠ 1) :
    (∑ l, Complex.normSq (ac (g ρ) l)) = 2*N K*(N K-1)-7 := by
  have e : ∑ l ∈ good K, (Complex.normSq (ac (g ρ) l):ℂ) =
      ((dim K*(N K-1):ℝ):ℂ) - 8 := by
    rw [sum_congr rfl (fun l hl => congrArg (fun x => (Complex.normSq x : ℂ)) (ac_value hρ hl)),
      character_orbit (fun z => (Complex.normSq (fourier (g ρ) z - 1):ℂ)),spectral_energy hρ,
      Fzero hρ]
    norm_num [Complex.normSq_apply]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,split_good,ac_zero,ac_one hρ,e]
  simp only [Complex.normSq_eq_conj_mul_self,map_sub,Complex.conj_ofReal,map_one,map_neg]
  unfold N
  push_cast
  ring

theorem fourth_exact (hρ : ρ ≠ 1) :
    ∑ z, Complex.normSq (fourier (g ρ) z)^2 =
      dim K * (2*N K*(N K-1)-7) := by rw [fourth_ac,auto_energy hρ]

end Spread.NT
