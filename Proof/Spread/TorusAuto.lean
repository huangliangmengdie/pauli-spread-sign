module

public import Spread.TorusChar

/-! The only new factor in the autocorrelation of a torus character
is a sign. The two signs belonging to reciprocal lags are opposite. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset Tor
open scoped ComplexConjugate
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [System K] [Twist K] [Canonical K]
variable {ρ : TC K}

lemma tg_energy (ρ : TC K) : ∑ u, Complex.normSq (tg ρ u) = dim K := by
  simp [tg_unit,dim]

lemma tac_zero (ρ : TC K) : ac (tg ρ) 0 = (dim K:ℂ) := by
  simp only [ac,add_zero,Complex.mul_conj,←Complex.ofReal_sum,tg_energy]

lemma tac_one (hρ : ρ ≠ 1) : ac (tg ρ) 1 = -1 := by
  simp only [ac,tg_bar,starRingEnd_self_apply,tg_dot hρ]

lemma torus_ratio (ρ : TC K) {l : K} (hl : l ≠ 0) (x : K) :
    tg ρ x * conj (tg ρ (x+l)) = tg ρ ((x*(x+l+1)+nu)/l) := by
  rw [←tg_bar,tg,tg,tg,←map_mul,dot,frac,
    show x+(x+l+1)+1=l by bin_ring,ite_eq_right hl]

lemma tac_value (hρ : ρ ≠ 1) {l : K} (hl : l ∈ good K) :
    ac (tg ρ) l =
      (c (nu/(l+1)^2):ℂ)*fourier (tg ρ) (l/(l+1)^2) - 1 := by
  have l0 := (mem_good.mp hl).1
  have l1 := (mem_good.mp (plus_good hl)).1
  let h := l/(l+1)^2
  have h0 : h ≠ 0 := div_ne_zero l0 (pow_ne_zero 2 l1)
  have t (y : K) :
      tg ρ ((l+1)*y)*conj (tg ρ ((l+1)*y+l)) = tg ρ ((y^2+y)/h+nu/l) := by
    rw [torus_ratio _ l0]
    congr 1;unfold h;field_simp;ring
  rw [ac,←scale l1 (fun u => tg ρ u*conj (tg ρ (u+l)))]
  simp_rw [t]
  rw [sum_artinC (fun z => tg ρ (z/h+nu/l)),
    ←scale h0 (fun z => (1+(c z:ℂ))*tg ρ (z/h+nu/l))]
  simp only [mul_div_cancel_left₀ _ h0,add_mul,one_mul,sum_add_distrib,shift,tg_sum hρ]
  change -1+fourier (fun x => tg ρ (x+nu/l)) h = _
  rw [fourier_shift,show h*(nu/l)=nu/(l+1)^2 by unfold h;field_simp]
  unfold h;ring

lemma tac_pair (hρ : ρ ≠ 1) {l : K} (hl : l ∈ good K) :
    Complex.normSq (ac (tg ρ) l) + Complex.normSq (ac (tg ρ) l⁻¹) =
      2*(1 + Complex.normSq (fourier (tg ρ) (l/(l+1)^2))) := by
  have l0 := (mem_good.mp hl).1
  have l1 := (mem_good.mp (plus_good hl)).1
  have hi : l⁻¹ ∈ good K := by simpa using hl
  rw [tac_value hρ hl,tac_value hρ hi,
    show l⁻¹/(l⁻¹+1)^2=l/(l+1)^2 by rw [show l⁻¹+1=(l+1)/l by field_simp;ring];field_simp,
    show (nu:K)/(l⁻¹+1)^2=nu+nu/(l+1)^2 by
      rw [show l⁻¹+1=(l+1)/l by field_simp;ring];field_simp;bin_ring,
    c_add (nu:K),trace_nu]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.normSq_eq_conj_mul_self,
    map_sub,map_mul,map_neg,Complex.conj_ofReal,map_one,Complex.ofReal_neg,Complex.ofReal_one,
    Complex.ofReal_ofNat]
  rcases sign (nu/(l+1)^2) with e|e <;> rw [e] <;> push_cast <;> ring

lemma tac_energy (hρ : ρ ≠ 1) : (∑ l, Complex.normSq (ac (tg ρ) l)) = 2*(dim K)^2-3 := by
  have a : ∑ z, (1+(c z:ℂ))*(Complex.normSq (fourier (tg ρ) z):ℂ) =
      (dim K:ℂ)^2 - dim K := by
    have t (z : K) : (c z:ℂ)*(Complex.normSq (fourier (tg ρ) z):ℂ) =
        fourier (tg ρ) z * fourier (tg ρ) z := by
      rw [Complex.normSq_eq_conj_mul_self,tFbar,←mul_assoc,←mul_assoc,←sq,
        ←Complex.ofReal_pow,c_sq,Complex.ofReal_one,one_mul]
    simp only [add_mul,one_mul,t,sum_add_distrib,←Complex.ofReal_sum,parseval,tg_energy,
      fourier_dot,tg_dot hρ]
    push_cast
    ring
  have b : ∑ l ∈ good K, Complex.normSq (fourier (tg ρ) (l/(l+1)^2)) =
      (dim K)^2-dim K-2 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,character_orbit (fun z => (Complex.normSq (fourier (tg ρ) z):ℂ)),
      a,tFzero hρ]
    simp
  have p := sum_congr (s₁:=good K) rfl (fun l hl => tac_pair hρ hl)
  rw [sum_add_distrib,inv_good (fun l => Complex.normSq (ac (tg ρ) l)),←mul_sum,
    sum_add_distrib,b,good_const] at p
  rw [split_good,tac_zero,tac_one hρ,Complex.normSq_ofReal,Complex.normSq_neg,
    Complex.normSq_one]
  linarith

theorem tfourth_exact (hρ : ρ ≠ 1) :
    ∑ z, Complex.normSq (fourier (tg ρ) z)^2 =
      dim K * (2*(dim K)^2-3) := by rw [fourth_ac,tac_energy hρ]

end Spread.NT
