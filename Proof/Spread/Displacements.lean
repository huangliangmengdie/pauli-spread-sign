module

public import Spread.Plane
public import Spread.Pauli
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-! Displacement matrices with a phase convention adapted to the
anisotropic norm Q. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset Matrix
open scoped ComplexConjugate

variable {K : Type} [Field K] [System K] [Twist K]

def zetaP (a : Plane K) := q 1 a.1 * q nu a.2
lemma zeta_sq (a : Plane K) : zetaP a ^ 2 = (c (a.1^2+nu*a.2^2):ℂ) := by
  rw [zetaP,mul_pow,q_sq,q_sq,←Complex.ofReal_mul,←c_add,one_mul,sq,sq,mul_assoc]

lemma zeta_conj (a : Plane K) : conj (zetaP a)*zetaP a = 1 := by
  rw [zetaP,map_mul,mul_mul_mul_comm,conj_q,conj_q,one_mul]
lemma zeta_mul (a b : Plane K) :
    zetaP a * zetaP b * c (a.1*b.2) = (c (B a b):ℂ) * zetaP (a+b) := by
  have e : B a b = a.1*b.2 + (1*a.1*b.1+nu*a.2*b.2) := by unfold B;ring
  have h : (c (1*a.1*b.1+nu*a.2*b.2):ℂ)^2 = 1 := by
    rw [←Complex.ofReal_pow,c_sq];rfl
  rw [e,c_add,Complex.ofReal_mul]
  have p : zetaP (a+b) = zetaP a*zetaP b*c (1*a.1*b.1+nu*a.2*b.2) := by
    simp only [zetaP,Prod.fst_add,Prod.snd_add,q_add,c_add,Complex.ofReal_mul];ring
  rw [p]
  linear_combination -(zetaP a * zetaP b * c (a.1*b.2)) * h

variable [DecidableEq K]
def W (a : Plane K) : Matrix K K ℂ :=
  Matrix.of fun i j => if i+a.1=j then zetaP a * c (a.2*i) else 0

lemma W_apply (a : Plane K) (i j : K) :
    W a i j = if i+a.1=j then zetaP a*c (a.2*i) else 0 := rfl

@[simp] lemma W_zero : W (0:Plane K) = 1 := by
  ext i j
  simp [W_apply,Matrix.one_apply,zetaP]

lemma W_adj (a : Plane K) : (W a)ᴴ = (c (normP a):ℂ) • W a := by
  ext i j
  rw [Matrix.conjTranspose_apply,Complex.star_def,Matrix.smul_apply,smul_eq_mul,W_apply,W_apply]
  have iff : j + a.1=i ↔ i+a.1=j := by
    constructor <;> intro e
    · rw [←e,add_twice]
    rw [←e,add_twice]
  by_cases e : i+a.1=j
  · rw [ite_eq_left (iff.mpr e),ite_eq_left e,←e,map_mul,Complex.conj_ofReal]
    have p : normP a+a.2*a.1=a.1^2+nu*a.2^2 := by unfold normP;bin_ring
    have d : (c (normP a):ℂ) * c (a.2*a.1) = zetaP a ^ 2 := by
      rw [zeta_sq,←Complex.ofReal_mul,←c_add,p]
    rw [mul_add,c_add,Complex.ofReal_mul]
    have g : zetaP a^2 * conj (zetaP a) = zetaP a := by
      rw [sq,mul_assoc,mul_comm (zetaP a) (conj _),zeta_conj,mul_one]
    have h : (c (normP a):ℂ)^2 = 1 := by rw [←Complex.ofReal_pow,c_sq];rfl
    rw [←d] at g
    linear_combination (c (normP a):ℂ) * c (a.2*i)*g -
      (conj (zetaP a) * c (a.2*i) * c (a.2*a.1))*h
  rw [ite_eq_right (mt iff.mp e),ite_eq_right e,map_zero,mul_zero]

variable [Fintype K]

lemma W_mul (a b : Plane K) : W a * W b = (c (B a b):ℂ) • W (a+b) := by
  ext i j
  rw [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul]
  simp only [W_apply,ite_mul_off,Fintype.sum_ite_eq,Prod.fst_add,Prod.snd_add,add_assoc]
  by_cases h : i+(a.1+b.1)=j
  · rw [ite_eq_left h,ite_eq_left h,mul_add,add_mul,c_add,c_add,
      Complex.ofReal_mul,Complex.ofReal_mul,mul_comm b.2 a.1,
      ←mul_assoc (c (B a b):ℂ),←zeta_mul]
    ring
  simp [h]

lemma W_trace (a : Plane K) :
    (W a).trace = if a=0 then (dim K:ℂ) else 0 := by
  rcases a with ⟨x,z⟩
  by_cases hx : x=0
  · subst x
    simp only [trace,diag_apply,W_apply,add_zero,ite_true,←mul_sum,
      ←Complex.ofReal_sum,c_sum,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero,true_and]
    by_cases hz : z=0 <;> simp [hz,zetaP]
  simp [trace,W_apply,Prod.ext_iff,hx]

lemma W_dual (a b : Plane K) :
    (W a * (W b)ᴴ).trace = if a=b then (dim K:ℂ) else 0 := by
  rw [W_adj,Matrix.mul_smul,W_mul,trace_smul,trace_smul,W_trace,
    smul_eq_mul,smul_eq_mul]
  have e : a+b=0 ↔ a=b := by simp [Prod.ext_iff]
  simp only [e]
  by_cases h : a=b
  · subst a
    rw [ite_eq_left rfl,B_diag,←mul_assoc,←Complex.ofReal_mul,c_mul,Complex.ofReal_one,one_mul]
  simp [h]

end Spread.NT
