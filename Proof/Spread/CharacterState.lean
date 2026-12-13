module

public import Spread.Nonzero
public import Spread.AutoValue

/-! The Pauli expectations of a state whose nonzero coordinates are
the values of a multiplicative character, divided by √(q-1). -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset
open scoped ComplexConjugate
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [System K]
variable (ρ : MC K)

def psi : Vec K := fun i => ρ i / (Real.sqrt (N K):ℂ)

omit [DecidableEq K] [System K] in
lemma band_psi (x i : K) :
    band (psi ρ) (psi ρ) x i = ρ ((i+x)/i) / (N K:ℂ) := by
  rw [band,psi,psi,map_div₀,Complex.conj_ofReal,div_mul_div_comm,←sq,
    ←Complex.ofReal_pow,Real.sq_sqrt (N_pos K).le,bar_rho,←map_mul,
    mul_comm i⁻¹,←div_eq_mul_inv]

omit [System K] in
theorem psi_unit : UnitState (psi ρ) := by
  unfold UnitState
  apply Complex.ofReal_injective
  rw [←self_pair]
  have h (i : K) : conj (psi ρ i)*psi ρ i = ρ (i/i)/(N K:ℂ) := by
    simpa only [band,add_zero] using band_psi ρ 0 i
  rw [pair,split_zero]
  simp only [h,zero_div,MulChar.map_zero,zero_add]
  have m (i : K) (hi : i ∈ nz K) : ρ (i/i)/(N K:ℂ) = 1/(N K:ℂ) := by
    rw [div_self (mem_nz.mp hi),map_one]
  rw [sum_congr rfl m,nz_constC,mul_one_div,div_self (N_neC K),Complex.ofReal_one]

lemma infinite_r {x : K} (hx : x ≠ 0) :
    r (psi ρ) none x = -1/N K := by
  apply Complex.ofReal_injective
  rw [←expect,factor_coeff]
  simp only [phase,freq,disp,one_mul,fourier,band_psi,add_zero]
  rw [split_zero]
  simp only [zero_div,MulChar.map_zero,mul_zero,zero_add]
  have m (i : K) (hi : i ∈ nz K) :
      c (x*i) * (ρ (i/i)/(N K:ℂ)) = (c (x*i):ℂ) / N K := by
    rw [div_self (mem_nz.mp hi),map_one,mul_one_div]
  rw [sum_congr rfl m,←sum_div,←Complex.ofReal_sum,nz_orth,ite_eq_right hx]
  push_cast
  ring

omit [DecidableEq K] in
lemma slope_r (t : K) {x : K} (hx : x ≠ 0) :
    (r (psi ρ) (some t) x:ℂ) =
      q t x * fourier (g ρ) (t*x^2)/(N K:ℂ) := by
  rw [←expect,factor_coeff]
  simp only [phase,freq,disp,fourier,band_psi]
  rw [←scale hx (fun i => (c (t*x*i):ℂ)*(ρ ((i+x)/i)/(N K:ℂ)))]
  simp only [←mul_div_assoc,←sum_div]
  congr 2
  refine sum_congr rfl fun u _ => ?_
  rw [show t*x*(x*u)=t*x^2*u by ring]
  by_cases hu : u=0
  · simp [hu,MulChar.map_zero]
  rw [show (x*u+x)/(x*u) = (u+1)/u by field_simp]
  rfl

omit [DecidableEq K] in
lemma slope_square (t : K) {x : K} (hx : x ≠ 0) :
    (r (psi ρ) (some t) x)^2 =
      Complex.normSq (fourier (g ρ) (t*x^2))/(N K)^2 := by
  have e := congrArg Complex.normSq (slope_r ρ t hx)
  simpa only [Complex.normSq_ofReal,map_div₀,map_mul,q_norm,one_mul,sq] using e

lemma vertical_s2 : s2 (r (psi ρ) none) = 1/N K := by
  rw [s2,sum_congr rfl (fun x hx => congrArg (· ^ 2) (infinite_r ρ (mem_nz.mp hx))),nz_const]
  have h : dim K-1=N K := rfl
  rw [h];field_simp [N_ne K]

lemma vertical_s4 : s4 (r (psi ρ) none) = 1/(N K)^3 := by
  rw [s4,sum_congr rfl (fun x hx => congrArg (· ^ 4) (infinite_r ρ (mem_nz.mp hx))),nz_const]
  have h : dim K-1=N K := rfl
  rw [h];field_simp [N_ne K]

lemma vertical_s3 : s3 (r (psi ρ) none) = -(N K-1)/(N K)^2 := by
  have h (x : K) (hx : x ∈ nz K) (t : K) (ht : t ∈ good K) :
      r (psi ρ) none x*r (psi ρ) none (x*t)*r (psi ρ) none (x*(1+t)) =
        (-1/N K)^3 := by
    have h0 := mem_nz.mp hx
    have h1 : 1+t ≠ 0 := by rw [add_comm];exact (mem_good.mp (plus_good ht)).1
    rw [infinite_r ρ h0,infinite_r ρ (mul_ne_zero h0 (mem_good.mp ht).1),
      infinite_r ρ (mul_ne_zero h0 h1)]
    ring
  rw [s3,sum_congr rfl (fun x hx => sum_congr rfl (h x hx)),good_const,nz_const]
  rw [show dim K-1 = N K from rfl,show dim K-2=N K-1 by unfold N;ring]
  field_simp [N_ne K]

theorem psi_flat : variance (r (psi ρ) none) = 0 := by
  have h : r (psi ρ) none 0 = 1 := (r_zero _ _).trans (psi_unit _)
  rw [variance,third_split h,second_split h,vertical_s2,vertical_s3]
  field_simp [N_ne K]
  ring

end Spread.NT
