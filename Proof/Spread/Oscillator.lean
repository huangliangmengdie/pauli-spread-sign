module

public import Spread.Quantize

/-! A unitary representation of the torus, with character -1 off the
identity. The proof calculates its matrices in the Pauli basis. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset Matrix Tor
open scoped ComplexConjugate

variable {K : Type} [Field K] [System K] [Twist K] [Fintype K] [DecidableEq K]

def osc : Tor K → Matrix K K ℂ
  | top => 1
  | pt t => quant (radial t)

@[simp] lemma osc_one : osc (1:Tor K) = 1 := rfl
@[simp] lemma osc_point (t : K) : osc (pt t) = quant (radial t) := rfl

lemma osc_trace (t : K) : (osc (pt t)).trace = -1 := by
  rw [osc_point,quant_trace,radial,div_mul_cancel₀ _ (dim_neC K)]
  simp [normP]

lemma osc_adj (a : Tor K) : (osc a)ᴴ = osc (a⁻¹) := by
  cases a with
  | top => exact Matrix.conjTranspose_one
  | pt t =>
    rw [flipT,osc_point,osc_point,quant_adj]
    congr 1
    funext b
    simp only [radial,map_div₀,map_neg,Complex.conj_ofReal,add_mul,one_mul,c_add,
      Complex.ofReal_mul]
    ring

lemma osc_coeff (t : K) (a : Plane K) :
    (osc (pt t) * (W a)ᴴ).trace = -(c (t*normP a):ℂ) := by
  rw [osc_point,quant_dual,radial,div_mul_cancel₀ _ (dim_neC K)]

variable [Canonical K]

lemma osc_mul (x y : Tor K) : osc x * osc y = osc (x*y) := by
  rcases x with _|t
  · change osc 1 * _ = osc (1*y)
    rw [osc_one,one_mul,one_mul]
  rcases y with _|u
  · change _ * osc 1 = osc (pt t*1)
    rw [osc_one,mul_one,mul_one]
  rw [osc_point,osc_point,quant_mul,dot,frac]
  by_cases e : t+u+1=0
  · rw [ite_eq_left e,twist_special e]
    change _ = (1:Matrix K K ℂ)
    simp [quant,ite_smul]
  rw [ite_eq_right e,twist_ordinary e,osc_point]

theorem unitary (a : Tor K) : (osc a)ᴴ * osc a = 1 := by
  rw [osc_adj,osc_mul,inv_mul_cancel,osc_one]

end Spread.NT
