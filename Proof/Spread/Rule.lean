module

public import Spread.Duality

/-! The values of T divided by group size, with zero at the trivial
character. Both families obey the same affine transform rule. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset
open scoped ComplexConjugate
variable {R : Type} [CommMonoid R] [Fintype R]

def spectralSum (S : R → ℝ) (ρ : Dual R) := ∑ x, ρ x * (S x:ℂ)

structure Rule (w : Dual R → ℝ) (S : R → ℝ) (a b : ℝ) : Prop where
  at_one : w 1 = 0
  at_ne : ∀ ρ : Dual R, ρ ≠ 1 → (w ρ:ℂ) = (a:ℂ)+b*spectralSum S ρ

variable {w : Dual R → ℝ} {S : R → ℝ} {a b : ℝ}

lemma Rule.inv (p : Rule w S a b) (ρ : Dual R) : w ρ⁻¹ = w ρ := by
  by_cases h : ρ=1
  · simp [h]
  apply Complex.ofReal_injective
  have hh := congrArg (fun z : ℂ => conj z) (p.at_ne ρ h)
  simp only [spectralSum,map_add,map_mul,map_sum,Complex.conj_ofReal,←dual_inv] at hh
  rw [p.at_ne _ (inv_ne_one.mpr h),hh]
  rfl

lemma Rule.sq (p : Rule w S a b) (hs : ∀ x, S (x^2) = S x)
    (hsq : ∀ f : R → ℂ, ∑ x, f (x^2) = ∑ x, f x)
    {ρ : Dual R} (h : ρ ≠ 1) (h2 : ρ^2 ≠ 1) : w (ρ^2) = w ρ := by
  apply Complex.ofReal_injective
  rw [p.at_ne _ h2,p.at_ne _ h]
  have e : spectralSum S (ρ^2) = spectralSum S ρ := by
    unfold spectralSum
    rw [←hsq (fun x => ρ x*(S x:ℂ))]
    simp only [MulChar.pow_apply' ρ (by decide : (2:ℕ) ≠ 0),map_pow,hs]
  rw [e]

variable [DecidableEq R] [Fintype (Dual R)] [DecidableEq (Dual R)]

omit [DecidableEq (Dual R)] in
lemma synth_sum (S : R → ℝ) {x : R} (hx : IsUnit x) :
    (∑ ρ, conj (ρ x)*spectralSum S ρ) = (orderR R:ℂ) * S x := by
  simp only [spectralSum,mul_sum,←mul_assoc]
  rw [sum_comm]
  simp only [←sum_mul,primal_ortho hx,ite_mul_off,Fintype.sum_ite_eq']

lemma Rule.inverse (p : Rule w S a b) {t : ℝ} (ht : spectralSum S 1 = (t:ℂ))
    {x : R} (hx : IsUnit x) :
    synth w x = (↑(((if 1=x then orderR R else 0)-1)*a+(orderR R*S x-t)*b):ℂ) := by
  have e (ρ : Dual R) : conj (ρ x)*(w ρ:ℂ) =
      conj (ρ x)*(a:ℂ) + conj (ρ x)*spectralSum S ρ*b -
      if ρ=1 then (a:ℂ)+t*b else 0 := by
    by_cases hρ : ρ=1
    · subst ρ
      rw [p.at_one,MulChar.one_apply hx,ht]
      simp
    rw [p.at_ne _ hρ,ite_eq_right hρ]
    ring
  have z : (∑ ρ : Dual R, conj (ρ x)) = if 1=x then (orderR R:ℂ) else 0 := by
    simpa using primal_ortho hx 1
  rw [synth,sum_congr rfl (fun ρ _ => e ρ),sum_sub_distrib,sum_add_distrib,
    Fintype.sum_ite_eq',←sum_mul,z,←sum_mul,synth_sum S hx]
  push_cast
  split <;> push_cast <;> ring

lemma Rule.total (p : Rule w S a b) {t : ℝ} (ht : spectralSum S 1 = (t:ℂ)) :
    (∑ ρ, w ρ) = (orderR R-1)*a+(orderR R*S 1-t)*b := by
  have e := p.inverse ht isUnit_one
  rw [synth_one,ite_eq_left rfl] at e
  exact Complex.ofReal_injective e

end Spread.NT
