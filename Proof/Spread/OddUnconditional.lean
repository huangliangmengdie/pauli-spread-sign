module

public import Spread.OddGap
public import Spread.Classification

/-! A negative witness in every odd degree ≥ 3. The ensemble contains
only 2q−2 states. No estimate or range theorem for Kloosterman sums is
assumed. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Restriction
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [System K]

section Canonical
variable [Canonical K] [Twist K]

def Candidate (K : Type) [Field K] [Fintype K] [DecidableEq K] [System K]
    [Canonical K] [Twist K] :=
  (∃ ρ : MC K, ρ ≠ 1 ∧ T (psi ρ) < 0) ∨
  (∃ ρ : TC K, ρ ≠ 1 ∧ ∃ v : Vec K, UnitState v ∧ spectral ρ = Density.projector v ∧ T v < 0)

lemma select_candidate (h : NonnegativeS K → NonnegativeU K → False) : Candidate K := by
  by_cases hs : NonnegativeS K
  · have hu : ¬NonnegativeU K := h hs
    unfold NonnegativeU at hu
    push Not at hu
    obtain ⟨ρ,hρ⟩ := hu
    have hn : ρ ≠ 1 := by rintro rfl;rw [torus_rule.at_one] at hρ;exact lt_irrefl _ hρ
    obtain ⟨v,hv,e⟩ := spectral_pure hn
    rw [torus_value hn e hv] at hρ
    exact Or.inr ⟨ρ,hn,v,hv,e,by simpa using (div_lt_iff₀ (M_pos K)).mp hρ⟩
  unfold NonnegativeS at hs
  push Not at hs
  obtain ⟨ρ,hρ⟩ := hs
  have hn : ρ ≠ 1 := by rintro rfl;rw [split_rule.at_one] at hρ;exact lt_irrefl _ hρ
  rw [splitW,ite_eq_right hn] at hρ
  exact Or.inl ⟨ρ,hn,by simpa using (div_lt_iff₀ (N_pos K)).mp hρ⟩

lemma Candidate.negative (h : Candidate K) : Negative K := by
  rcases h with ⟨ρ,_,ht⟩|⟨_,_,v,hv,_,ht⟩
  · exact ⟨psi ρ,psi_unit ρ,ht⟩
  exact ⟨v,hv,ht⟩

theorem odd_candidate {n : ℕ} (ho : Odd n) (hn : 3 ≤ n) (he : Fintype.card K = 2^n) :
    Candidate K := select_candidate (odd_balance ho hn he)
end Canonical

theorem denormalize (h : ∀ (s : System K) (_ : @Canonical K _ s)
    (_ : @Twist K _ s), @Negative K _ _ s) : Negative K := by
  let previous : System K := inferInstance
  obtain ⟨s,hs⟩ := normalize_system K
  obtain ⟨ν,hν⟩ := @System.nontrivial K _ s
  obtain ⟨v,hv,ht⟩ := h s hs ⟨ν,hν⟩
  refine ⟨lift (RingHom.id K) v,unit _ hv,?_⟩
  have e := @Restriction.total K K _ _ _ _ s previous _ _ (RingHom.id K) v
  rw [show ratio K K=1 from div_self (dim_ne K),sub_self,zero_div,zero_mul,
    add_zero,one_mul] at e
  exact e.trans_lt ht

theorem binary_odd {n : ℕ} (ho : Odd n) (hn : 3 ≤ n) (he : Fintype.card K = 2^n) :
    Negative K := by
  apply denormalize
  intro s hs ht
  exact (odd_candidate ho hn he).negative

end Spread.NT
