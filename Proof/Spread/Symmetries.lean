module

public import Spread.TwoWeights
public import Spread.Orbit

/-! Frobenius symmetry for the two scores and elementary divisibility
conditions on the periods. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset Tor

section General
variable {G : Type} [Group G]
lemma odd_sq_one {x : G} (ho : Odd (orderOf x)) : x^2=1 ↔ x=1 := by
  refine ⟨fun h => ?_,by rintro rfl;rw [one_pow]⟩
  have hd := orderOf_dvd_of_pow_eq_one h
  have p := Nat.odd_iff.mp ho
  have u := Nat.le_of_dvd (by decide : (0:ℕ)<2) hd
  rw [←orderOf_eq_one_iff]
  omega
end General

section General
variable {R : Type} [CommMonoid R] [Fintype R]
variable {w : Dual R → ℝ} {S : R → ℝ} {a b : ℝ}

lemma Rule.sym (p : Rule w S a b) (hs : ∀ x, S (x^2) = S x)
    (hsq : ∀ f : R → ℂ, ∑ x, f (x^2) = ∑ x, f x)
    (ho : ∀ ρ : Dual R, Odd (orderOf ρ)) : SymWeight w := by
  refine ⟨p.at_one,p.inv,fun x => ?_⟩
  by_cases h : x=1
  · simp [h]
  exact p.sq hs hsq h (mt (odd_sq_one (ho x)).mp h)
end General

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [System K] [Canonical K]

omit [System K] [Canonical K] in
lemma split_dvd (ρ : MC K) : orderOf ρ ∣ Fintype.card K-1 := by
  rw [←Fintype.card_units]
  exact orderOf_dvd_of_pow_eq_one ρ.pow_card_eq_one

omit [System K] [Canonical K] in
lemma split_odd (hb : Even (Fintype.card K)) (ρ : MC K) : Odd (orderOf ρ) := by
  apply Odd.of_dvd_nat _ (split_dvd ρ)
  have hn : 1 < Fintype.card K := Fintype.one_lt_card
  rw [Nat.even_iff] at hb
  rw [Nat.odd_iff];omega

lemma split_sq_all (x : K) : surface (x^2) = surface x := by
  by_cases hx : x=0
  · simp [hx]
  by_cases h1 : x=1
  · simp [h1]
  have hp : x+1 ≠ 0 := by simpa using h1
  have e : (x+1)⁻¹ ∈ good K := by simp [hp,hx]
  have k := surface_sq e
  rw [show ((x+1)⁻¹+1)/(x+1)⁻¹=x by field_simp;bin_ring] at k
  exact k

lemma split_sym (hb : Even (Fintype.card K)) : SymWeight (splitW (K:=K)) :=
  split_rule.sym split_sq_all sq_sum (split_odd hb)

variable [Twist K]

lemma torus_dvd (ρ : TC K) : orderOf ρ ∣ Fintype.card K+1 := by
  rw [←tor_card,Fintype.card_congr (toUnits (G:=Tor K)).toEquiv]
  exact orderOf_dvd_of_pow_eq_one ρ.pow_card_eq_one

lemma torus_odd (hb : Even (Fintype.card K)) (ρ : TC K) : Odd (orderOf ρ) :=
  Odd.of_dvd_nat (by rw [Nat.odd_iff];rw [Nat.even_iff] at hb;omega) (torus_dvd ρ)

lemma torus_perm (f : Tor K → ℂ) : ∑ x, f (x^2) = ∑ x, f x := by
  rw [tor_sum,tor_sum f,show (top:Tor K)=1 from rfl,one_pow]
  simp only [pt_sq]
  rw [sq_sum (fun x => f (pt (x+nu))),shift nu (fun x => f (pt x))]

lemma torus_sym (hb : Even (Fintype.card K)) : SymWeight (torusW (K:=K)) :=
  torus_rule.sym tsurface_sq torus_perm (torus_odd hb)

end Spread.NT
