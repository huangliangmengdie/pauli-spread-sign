module

public import Spread.Torus
public import Spread.Auto
public import Spread.Characters

/-! Characters of the nonsplit torus and their pullback to the affine
part of the projective line. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset Tor
open scoped ComplexConjugate

section General
variable {R : Type} [CommMonoid R] [Fintype R]
abbrev Dual (R : Type) [CommMonoid R] := MulChar R ℂ

lemma dual_norm (ρ : Dual R) {x : R} (hx : IsUnit x) : ‖ρ x‖ = 1 := by
  classical
  have hn : Fintype.card Rˣ ≠ 0 := Fintype.card_ne_zero
  apply Complex.norm_eq_one_of_pow_eq_one _ hn
  rw [←MulChar.pow_apply' ρ hn,ρ.pow_card_eq_one,MulChar.one_apply hx]

lemma dual_inv (ρ : Dual R) (x : R) : ρ⁻¹ x = conj (ρ x) := by
  rw [MulChar.inv_apply_eq_inv']
  by_cases hx : IsUnit x
  · exact Complex.inv_eq_conj (dual_norm ρ hx)
  simp [MulChar.map_nonunit _ hx]

end General

def M (K : Type) [Fintype K] := dim K+1
lemma M_pos (K : Type) [Field K] [Fintype K] : 0 < M K :=
  add_pos (dim_pos K) zero_lt_one
lemma M_ne (K : Type) [Field K] [Fintype K] : M K ≠ 0 := (M_pos K).ne'
lemma M_neC (K : Type) [Field K] [Fintype K] : (M K:ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (M_ne K)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [System K] [Twist K] [Canonical K]
abbrev TC (K : Type) [Field K] [DecidableEq K] [System K] [Twist K] [Canonical K] :=
  Dual (Tor K)

scoped instance tcFintype : Fintype (TC K) := Fintype.ofFinite _
scoped instance tcDecidable : DecidableEq (TC K) := Classical.decEq _

def tg (ρ : TC K) (x : K) := ρ (pt x)

omit [Fintype K] in
lemma tc_one (ρ : TC K) : ρ top = 1 := ρ.map_one

lemma tc_inv (ρ : TC K) (x : Tor K) : ρ (x⁻¹) = conj (ρ x) := by
  rw [←dual_inv,MulChar.inv_apply_eq_inv']
  exact ρ.toMonoidHom.map_inv _

lemma tg_bar (ρ : TC K) (x : K) : tg ρ (x+1) = conj (tg ρ x) :=
  tc_inv ρ (pt x)

lemma tg_unit (ρ : TC K) (x : K) : Complex.normSq (tg ρ x) = 1 := by
  rw [Complex.normSq_eq_norm_sq,tg,dual_norm ρ (Group.isUnit _),one_pow]

lemma tg_sum {ρ : TC K} (hρ : ρ ≠ 1) : ∑ x, tg ρ x = -1 := by
  have h := MulChar.sum_eq_zero_of_ne_one hρ
  rw [tor_sum,tc_one] at h
  unfold tg
  linear_combination h

lemma tg_dot {ρ : TC K} (hρ : ρ ≠ 1) : ∑ x, tg ρ x * tg ρ x = -1 := by
  have p (x : K) : tg ρ x * tg ρ x = tg ρ (x^2+nu) := by
    rw [tg,tg,←map_mul,←sq,pt_sq]
  simp_rw [p]
  rw [sq_sum (fun y => tg ρ (y+nu)),shift,tg_sum hρ]

lemma tg_cross (ρ : TC K) : ∑ x, tg ρ x * tg ρ (x+1) = (dim K:ℂ) := by
  simp only [tg_bar,Complex.mul_conj,tg_unit,sum_const,card_univ,nsmul_eq_mul,
    Complex.ofReal_one,mul_one,dim,Complex.ofReal_natCast]

lemma tFzero {ρ : TC K} (hρ : ρ ≠ 1) : fourier (tg ρ) (0:K) = -1 := by
  simpa [fourier] using tg_sum hρ
lemma tFbar (ρ : TC K) (z : K) :
    conj (fourier (tg ρ) z) = (c z:ℂ)*fourier (tg ρ) z := by
  rw [bar_fourier]
  simp only [←tg_bar,fourier_shift,mul_one]

omit [Field K] [System K] [Twist K] [Canonical K] [DecidableEq K] in
lemma cardM : (Fintype.card (Tor K):ℂ) = (M K:ℂ) := by simp [M,dim,tor_card]

end Spread.NT
