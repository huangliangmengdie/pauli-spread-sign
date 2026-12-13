module

public import Spread.Oscillator
public import Spread.TorusChar
public import Spread.DensityCore

/-! Rank-one spectral projections for all nontrivial torus characters.
In particular the states used for the moment test really are pure states. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset Matrix Tor
open scoped ComplexConjugate ComplexOrder
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [System K] [Twist K] [Canonical K]

def spectral (ρ : TC K) := ((M K:ℂ)⁻¹) • ∑ t, ρ t • osc t

lemma spectral_adj (ρ : TC K) : (spectral ρ)ᴴ = spectral ρ := by
  simp only [spectral,conjTranspose_smul,Complex.star_def,map_inv₀,Complex.conj_ofReal,
    conjTranspose_sum,osc_adj,←tc_inv]
  congr 1
  exact Equiv.sum_comp (Equiv.inv (Tor K)) (fun t => ρ t • osc t)

lemma osc_stationary (ρ : TC K) (x : Tor K) : ρ x • osc x * spectral ρ = spectral ρ := by
  rw [spectral,Matrix.mul_smul,mul_sum]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,←map_mul,osc_mul]
  simp only [mul_comm x]
  congr 1
  exact Equiv.sum_comp (Equiv.mulRight x) (fun t => ρ t • osc t)

lemma spectral_sq (ρ : TC K) : spectral ρ * spectral ρ = spectral ρ := by
  conv_lhs => lhs;rw [spectral]
  rw [Matrix.smul_mul,sum_mul]
  simp only [osc_stationary,sum_const,card_univ,←Nat.cast_smul_eq_nsmul ℂ,cardM,
    smul_smul,inv_mul_cancel₀ (M_neC K),one_smul]

lemma spectral_trace {ρ : TC K} (hρ : ρ ≠ 1) : (spectral ρ).trace = 1 := by
  have e : (∑ t, ρ (pt t) * (-1)) = 1 := by
    simp only [mul_neg,mul_one,sum_neg_distrib]
    change -(∑ t, tg ρ t) = 1
    rw [tg_sum hρ,neg_neg]
  rw [spectral,trace_smul,smul_eq_mul,trace_sum,tor_sum,trace_smul,smul_eq_mul,tc_one]
  simp only [trace_smul,smul_eq_mul,osc_trace,e,one_mul]
  change (M K:ℂ)⁻¹ * ((1:Matrix K K ℂ).trace+1) = 1
  rw [trace_one,←show (dim K:ℂ)=(Fintype.card K:ℂ) by simp [dim],
    ←Complex.ofReal_one,←Complex.ofReal_add]
  exact inv_mul_cancel₀ (M_neC K)

theorem spectral_pure {ρ : TC K} (hρ : ρ ≠ 1) :
    ∃ v : Vec K, UnitState v ∧ spectral ρ = Density.projector v := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (spectral ρ)
  rw [spectral_adj,spectral_sq] at h
  refine Density.Valid.rank_one ⟨h,spectral_trace hρ⟩ ?_
  rw [Density.purity,spectral_sq,spectral_trace hρ,Complex.one_re]

lemma spectral_coeff (ρ : TC K) {a : Plane K} (ha : a ≠ 0) :
    (spectral ρ * (W a)ᴴ).trace = -fourier (tg ρ) (normP a) / M K := by
  have e : (osc (top:Tor K) * (W a)ᴴ).trace = 0 := by
    rw [show osc (top:Tor K)=1 by rfl,one_mul,W_adj,trace_smul,W_trace,ite_eq_right ha,
      smul_zero]
  rw [spectral,Matrix.smul_mul,sum_mul,trace_smul,smul_eq_mul,trace_sum,tor_sum]
  simp only [Matrix.smul_mul,trace_smul,smul_eq_mul,e,mul_zero,zero_add,osc_coeff,
    mul_neg,sum_neg_distrib,fourier,tg,div_eq_mul_inv]
  simp only [mul_comm]
  rw [mul_neg]
end Spread.NT
