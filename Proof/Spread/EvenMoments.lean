module

public import Spread.CharacterState

/-! The moments of even order in the character-state calculation. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [System K] {ρ : MC K}

lemma s2_zero (hρ : ρ ≠ 1) : s2 (r (psi ρ) (some 0)) = 1/N K := by
  have e (x : K) (hx : x ∈ nz K) : (r (psi ρ) (some 0) x)^2 = 1/(N K)^2 := by
    rw [slope_square ρ 0 (mem_nz.mp hx),zero_mul,Fzero hρ]
    simp
  rw [s2,sum_congr rfl e,nz_const,show dim K-1=N K from rfl]
  field_simp [N_ne K]

lemma s2_slope (hρ : ρ ≠ 1) {t : K} (ht : t ≠ 0) :
    s2 (r (psi ρ) (some t)) = 1-2/(N K)^2 := by
  have e : (∑ z ∈ nz K, Complex.normSq (fourier (g ρ) z)) = dim K*(N K-1)-1 := by
    have h := parseval (g ρ)
    rw [g_energy,split_zero,Fzero hρ] at h
    norm_num at h
    linarith
  rw [s2,sum_congr rfl (fun x hx => slope_square ρ t (mem_nz.mp hx)),←sum_div,
    sq_nz (fun x => Complex.normSq (fourier (g ρ) (t*x))),
    scale_nz ht (fun x => Complex.normSq (fourier (g ρ) x)),e]
  field_simp [N_ne K]
  unfold N; ring

theorem second_exact (hρ : ρ ≠ 1) :
    (∑ b, s2 (r (psi ρ) b)^2) =
      2/(N K)^2 + N K * (1-2/(N K)^2)^2 := by
  rw [Fintype.sum_option,vertical_s2,split_zero,s2_zero hρ,
    sum_congr rfl (fun t ht => congrArg (· ^ 2) (s2_slope hρ (mem_nz.mp ht))),
    nz_const,show dim K-1=N K from rfl]
  ring

variable [Canonical K]

theorem fourth_state (hρ : ρ ≠ 1) :
    (∑ b, s4 (r (psi ρ) b)) =
      (1+dim K*(2*N K*(N K-1)-7))/(N K)^3 := by
  have e (x : K) (hx : x ∈ nz K) : ∑ t : K, r (psi ρ) (some t) x ^ 4 =
      dim K*(2*N K*(N K-1)-7)/(N K)^4 := by
    have p (t : K) : r (psi ρ) (some t) x ^ 4 =
        Complex.normSq (fourier (g ρ) (x^2*t))^2 / N K ^ 4 := by
      rw [show (4:ℕ)=2*2 by decide,pow_mul,slope_square _ _ (mem_nz.mp hx),
        div_pow,←pow_mul,mul_comm t]
    simp_rw [p]
    rw [←sum_div,scale (pow_ne_zero 2 (mem_nz.mp hx))
      (fun z => Complex.normSq (fourier (g ρ) z)^2),fourth_exact hρ]
  rw [Fintype.sum_option,vertical_s4]
  conv_lhs =>
    arg 2
    unfold s4
    rw [sum_comm,sum_congr rfl e,nz_const]
  rw [show dim K-1=N K from rfl]
  field_simp [N_ne K]

end Spread.NT
