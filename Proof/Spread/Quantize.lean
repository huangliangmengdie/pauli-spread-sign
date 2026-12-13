module

public import Spread.Displacements
public import Spread.Multiplicative

/-! Twisted convolution in the displacement basis. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset Matrix
open scoped ComplexConjugate
variable {K : Type} [Field K] [System K] [Twist K] [Fintype K] [DecidableEq K]

def quant (f : Plane K → ℂ) := ∑ a, f a • W a
def twisted (f g : Plane K → ℂ) (b : Plane K) :=
  ∑ a, f a * g (a+b) * c (B a (a+b))

lemma quant_mul (f g : Plane K → ℂ) :
    quant f * quant g = quant (twisted f g) := by
  have e (a : Plane K) : (∑ b, f a • W a * (g b • W b)) =
      ∑ b, (f a*g (a+b)*c (B a (a+b))) • W b := by
    rw [←Equiv.sum_comp (Equiv.addLeft a) (fun b => f a • W a * (g b • W b))]
    refine sum_congr rfl fun b _ => ?_
    have p : a+(a+b)=b := by ext <;> simp
    simp only [Equiv.coe_addLeft,Matrix.smul_mul,Matrix.mul_smul,W_mul,p,smul_smul,
      mul_assoc,mul_left_comm]
  unfold quant
  rw [sum_mul]
  simp only [mul_sum,e,twisted,sum_smul]
  exact sum_comm

lemma quant_adj (f : Plane K → ℂ) :
    (quant f)ᴴ = quant (fun a => conj (f a) * (c (normP a):ℂ)) := by
  simp only [quant,conjTranspose_sum,conjTranspose_smul,W_adj,smul_smul,Complex.star_def]

lemma quant_trace (f : Plane K → ℂ) : (quant f).trace = f 0 * dim K := by
  simp only [quant,trace_sum,trace_smul,smul_eq_mul,W_trace,mul_ite,mul_zero,Fintype.sum_ite_eq']

lemma quant_dual (f : Plane K → ℂ) (b : Plane K) :
    (quant f * (W b)ᴴ).trace = f b * dim K := by
  simp only [quant,sum_mul,trace_sum,Matrix.smul_mul,trace_smul,smul_eq_mul,W_dual,
    mul_ite,mul_zero,Fintype.sum_ite_eq']

def radial (t : K) (a : Plane K) := -(c (t*normP a):ℂ)/(dim K:ℂ)

omit [DecidableEq K] in
lemma twist_radial (t u : K) (b : Plane K) :
    twisted (radial t) (radial u) b =
      (c (u*normP b):ℂ) * (↑(∑ a, c ((t+u+1)*normP a+cross u a b)):ℂ) / (dim K:ℂ)^2 := by
  simp only [twisted,radial,Complex.ofReal_sum,mul_sum,sum_div]
  refine sum_congr rfl fun a _ => ?_
  have e : t*normP a+u*normP (a+b)+B a (a+b) =
      u*normP b+((t+u+1)*normP a+cross u a b) := by
    rw [norm_add,B_right,B_diag,cross];ring
  have h := congrArg (fun x => (c x:ℂ)) e
  simp only [c_add,Complex.ofReal_mul] at h
  rw [show c (u*normP b) * (↑(c ((t+u+1)*normP a+cross u a b)):ℂ) =
      (c (t*normP a):ℂ) * c (u*normP (a+b)) * c (B a (a+b))
      by simp only [c_add,Complex.ofReal_mul];exact h.symm]
  ring

variable [Canonical K]

lemma twist_ordinary {t u : K} (h : t+u+1 ≠ 0) :
    twisted (radial t) (radial u) = radial ((t*u+nu)/(t+u+1)) := by
  funext b
  rw [twist_radial,gauss_shift h,Complex.ofReal_mul,Complex.ofReal_neg,radial]
  have p : (t*u+nu)/(t+u+1)=u+Q u/(t+u+1) := by
    unfold Q
    field_simp
    bin_ring
  rw [p,add_mul,c_add,Complex.ofReal_mul]
  field_simp [dim_neC K]

lemma twist_special {t u : K} (h : t+u+1=0) :
    twisted (radial t) (radial u) = fun b => if b=0 then 1 else 0 := by
  funext b
  rw [twist_radial,h]
  simp only [zero_mul,zero_add,cross_char]
  by_cases hb : b=0
  · simp [hb,normP,dim_ne]
  simp [hb]

end Spread.NT
