module

public import Spread.TorusState
public import Spread.Triple

/-! Matching the Weyl displacement convention to the Hermitian row
convention. The conjugation of phase in omega is important for labels
where the phase is imaginary. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset Matrix
open scoped ComplexConjugate

variable {K : Type} [Field K] [System K] [Twist K]

def labelP (b : Rows K) (x : K) : Plane K := (disp b x, freq b x)
def slope (b : Rows K) := normP (labelP b 1)
def omegaP (b : Rows K) (x : K) := conj (phase b x) * zetaP (labelP b x)

omit [System K] [Twist K] in
lemma label_ne (b : Rows K) {x : K} (hx : x ≠ 0) : labelP b x ≠ 0 := by
  cases b <;> simp [Prod.ext_iff,labelP,freq,disp,hx]

lemma norm_label (b : Rows K) (x : K) :
    normP (labelP b x) = x^2*slope b := by
  cases b <;> simp only [normP,slope,labelP,freq,disp] <;> ring

lemma omega_unit (b : Rows K) (x : K) : Complex.normSq (omegaP b x) = 1 := by
  cases b <;> simp [omegaP,phase,zetaP,map_mul]

lemma omega_triple (b : Rows K) (x t : K) :
    omegaP b x * omegaP b (x*t) * omegaP b (x*(1+t)) =
      (c ((1+t+t^2)*(x^2*slope b)):ℂ) := by
  cases b with
  | none => simpa [omegaP,labelP,disp,freq,phase,zetaP,slope,normP] using
      phase_three (nu:K) x t
  | some s =>
    have e := congrArg (fun z : ℂ => conj z) (phase_three s x t)
    rw [Complex.conj_ofReal] at e
    simp only [map_mul] at e
    simp only [omegaP,labelP,disp,freq,phase,zetaP,slope,normP]
    calc
      _ = (conj (q s x) * conj (q s (x*t)) * conj (q s (x*(1+t)))) *
          (q 1 x * q 1 (x*t) * q 1 (x*(1+t))) *
          (q nu (s*x) * q nu (s*x*t) * q nu (s*x*(1+t))) := by
            simp only [mul_assoc]
            ring
      _ = _ := by
        rw [e,phase_three,phase_three,←Complex.ofReal_mul,←Complex.ofReal_mul,←c_add,←c_add]
        congr 2
        ring

variable [Fintype K] [DecidableEq K]

lemma pure_coeff (v : Vec K) (a : Plane K) :
    (Density.projector v * (W a)ᴴ).trace =
      conj (zetaP a * fourier (band v v a.1) a.2) := by
  simp only [trace,diag_apply,Matrix.mul_apply,Density.projector,Matrix.vecMulVec_apply,
    Matrix.conjTranspose_apply,Complex.star_def,W_apply,apply_ite (conj),map_zero,
    mul_ite,mul_zero,Fintype.sum_ite_eq,fourier,band,mul_sum,map_sum]
  simp only [map_mul,starRingEnd_self_apply]
  exact sum_congr rfl fun i _ => by ring

lemma pure_r (v : Vec K) (b : Rows K) (x : K) :
    (r v b x:ℂ) = omegaP b x * (Density.projector v * (W (labelP b x))ᴴ).trace := by
  rw [pure_coeff,←Complex.conj_ofReal,←expect,factor_coeff,omegaP,map_mul,map_mul]
  have h : zetaP (labelP b x)*conj (zetaP (labelP b x)) = 1 :=
    (mul_comm _ _).trans (zeta_conj _)
  change _ = conj (phase b x) * zetaP (labelP b x) *
    (conj (zetaP (labelP b x)) * conj (fourier (band v v (disp b x)) (freq b x)))
  linear_combination -conj (phase b x)*conj (fourier (band v v (disp b x)) (freq b x))*h

variable [Canonical K] {ρ : TC K} {v : Vec K}

omit [Fintype K] [DecidableEq K] in
lemma slope_ne (b : Rows K) : slope b ≠ 0 :=
  fun h => label_ne b one_ne_zero ((norm_eq _).mp h)

lemma torus_r (h : spectral ρ = Density.projector v) (b : Rows K) {x : K} (hx : x ≠ 0) :
    (r v b x:ℂ) = -omegaP b x * fourier (tg ρ) (x^2*slope b) / (M K:ℂ) := by
  rw [pure_r,←h,spectral_coeff ρ (label_ne b hx),norm_label]
  ring

lemma torus_square (h : spectral ρ = Density.projector v) (b : Rows K) {x : K} (hx : x ≠ 0) :
    r v b x ^ 2 = Complex.normSq (fourier (tg ρ) (x^2*slope b))/(M K)^2 := by
  have e := congrArg Complex.normSq (torus_r h b hx)
  simpa only [Complex.normSq_ofReal,map_div₀,map_mul,Complex.normSq_neg,omega_unit,one_mul,sq]
    using e

end Spread.NT
