module

public import Spread.TorusChar

/-! Orthogonality and Parseval for both multiplicative character spaces.
We allow a commutative monoid, with characters zero off its units. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset
open scoped ComplexConjugate
variable {R : Type} [CommMonoid R] [Fintype R] [DecidableEq R]

def orderR (R : Type) [CommMonoid R] [Fintype R] [DecidableEq R] : ℝ :=
  Fintype.card Rˣ

lemma orderR_pos (R : Type) [CommMonoid R] [Fintype R] [DecidableEq R] : 0 < orderR R := by
  unfold orderR;positivity

omit [Fintype R] [DecidableEq R] in
lemma char_unit (ρ : Dual R) (u : Rˣ) : ρ (↑(u⁻¹)) = (ρ (↑u))⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [←map_mul,Units.inv_mul,map_one]

lemma dual_ortho (ρ σ : Dual R) [DecidableEq (Dual R)] :
    ∑ x, conj (ρ x) * σ x = if σ=ρ then (orderR R:ℂ) else 0 := by
  simp only [←dual_inv,←MulChar.mul_apply]
  by_cases h : σ=ρ
  · subst σ
    rw [inv_mul_cancel,ite_eq_left rfl,MulChar.sum_one_eq_card_units]
    simp [orderR]
  rw [ite_eq_right h,MulChar.sum_eq_zero_of_ne_one (show ρ⁻¹*σ ≠ 1 by
    rw [Ne,inv_mul_eq_one];exact Ne.symm h)]

variable [Fintype (Dual R)]

attribute [local instance] roots

lemma dual_count : (Fintype.card (Dual R):ℂ) = (orderR R:ℂ) := by
  have e := MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity R ℂ
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at e
  simp [orderR,Dual,e]

lemma dual_sum (x : R) : ∑ ρ : Dual R, ρ x = if x=1 then (orderR R:ℂ) else 0 := by
  by_cases h : x=1
  · simp [h,dual_count]
  obtain ⟨ρ,hρ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity R ℂ h
  have e := Equiv.sum_comp (Equiv.mulLeft ρ) (fun χ => χ x)
  change (∑ χ : Dual R, (ρ*χ) x) = ∑ χ : Dual R, χ x at e
  simp only [MulChar.mul_apply,←mul_sum] at e
  rw [ite_eq_right h]
  exact (mul_eq_zero.mp (show (ρ x-1)*∑ χ : Dual R, χ x=0 by
    rw [sub_mul,one_mul,e,sub_self])).resolve_left (sub_ne_zero.mpr hρ)

lemma primal_ortho {x : R} (hx : IsUnit x) (y : R) :
    (∑ ρ : Dual R, conj (ρ x)*ρ y) = if y=x then (orderR R:ℂ) else 0 := by
  have e (ρ : Dual R) : conj (ρ x) = ρ (↑(hx.unit⁻¹)) := by
    rw [char_unit,hx.unit_spec,←dual_inv,MulChar.inv_apply_eq_inv']
  simp only [e,←map_mul,dual_sum,Units.inv_mul_eq_one,hx.unit_spec,eq_comm (a:=x) (b:=y)]

def synth (w : Dual R → ℝ) (x : R) : ℂ := ∑ ρ, conj (ρ x) * w ρ

omit [DecidableEq R] [Fintype R] in
lemma synth_one (w : Dual R → ℝ) : synth w 1 = (↑(∑ ρ, w ρ):ℂ) := by
  simp [synth,Complex.ofReal_sum]

omit [DecidableEq R] [Fintype R] in
lemma synth_nonunit (w : Dual R → ℝ) {x : R} (hx : ¬IsUnit x) : synth w x = 0 := by
  simp [synth,MulChar.map_nonunit _ hx]

variable [DecidableEq (Dual R)]
lemma synth_pair (w : Dual R → ℝ) (σ : Dual R) :
    ∑ x, synth w x * σ x = (orderR R:ℂ) * w σ := by
  unfold synth
  simp only [sum_mul]
  rw [sum_comm]
  have p (ρ : Dual R) : (∑ x, conj (ρ x) * w ρ * σ x) =
      (if σ=ρ then (orderR R:ℂ)*w ρ else 0) := by
    simp_rw [mul_right_comm (conj (ρ _)) (↑(w ρ):ℂ),←sum_mul,dual_ortho,ite_mul_off]
  simp only [p,Fintype.sum_ite_eq]

theorem dual_parseval (w : Dual R → ℝ) :
    ∑ x, Complex.normSq (synth w x) = orderR R * ∑ ρ, w ρ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,←Complex.mul_conj]
  have b (x : R) : conj (synth w x) = ∑ ρ, ρ x * w ρ := by
    simp [synth]
  simp only [b,mul_sum]
  rw [sum_comm]
  simp only [←mul_assoc,←sum_mul,synth_pair,Complex.ofReal_mul,sq]

end Spread.NT
