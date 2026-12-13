module

public import Spread.EvenMoments
public import Spread.ThirdMoment
public import Spread.Weighting
public import Spread.Range

/-! From binary exponential sums to physical quantum states. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [System K] [Canonical K]

def score (ρ : MC K) := 2*(N K)^3 * T (psi ρ)

set_option maxHeartbeats 1400000 in
theorem score_formula : Expansion (score (K:=K)) := by
  intro ρ hρ
  have h := terms (psi_unit ρ)
  rw [second_exact hρ,fourth_state hρ] at h
  have p : score ρ = (N K)^3 * (2*T (psi ρ)) := by unfold score;ring
  rw [p,h,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_sub,third_exact hρ]
  unfold baseTerm
  push_cast
  field_simp [N_neC K]
  unfold N
  push_cast
  ring

theorem trig_identity {k : K} (hk : k ∈ good K) (hc : c (1:K) = -1) :
    (∑ ρ ∈ mcNontrivial K, trig ((k+1)/k) ρ * (2*N K^3*T (psi ρ))) =
      3*dim K*(-2*(N K)^2*kl (k^3*(k+1))^2+
        5*(dim K)^3-27*(dim K)^2+50*dim K+2) :=
  weighted_formula score_formula hc hk

theorem negative_character (hc : c (1:K) = -1) (hd : 5 ≤ dim K)
    {k : K} (hk : k ∈ good K) (hl : 5*dim K ≤ 2*kl (k^3*(k+1))^2) :
    ∃ ρ : MC K, ρ ≠ 1 ∧ T (psi ρ) < 0 := by
  obtain ⟨ρ,hρ,h⟩ := select_negative score_formula hc hd hk hl
  have p := N_pos K
  refine ⟨ρ,hρ,?_⟩
  by_contra! he
  exact h.not_ge (mul_nonneg (by positivity) he)

theorem odd_character {n : ℕ} (ho : Odd n) (hn : 5 ≤ n)
    (he : Fintype.card K = 2^n) (input : RangeInput K) :
    ∃ ρ : MC K, ρ ≠ 1 ∧ T (psi ρ) < 0 := by
  obtain ⟨k,hk,hl⟩ := large_value ho hn he input
  have hd : 5 ≤ dim K := by
    have h : 2^5 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) hn
    rw [dim,he];exact_mod_cast (by omega : 5 ≤ 2^n)
  exact negative_character (minus_one (he ▸ mod_card ho)) hd hk hl

end Spread.NT
