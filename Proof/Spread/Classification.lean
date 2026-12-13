module

public import Spread.Odd
public import Spread.Families

/-! An optional alternative route using the classical binary Kloosterman
range theorem, plus phase normalization and the two small cases.
The main classification in Spread.Threshold has no range hypothesis. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset Restriction Binary

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [System K]

/-- Rescaling the original characteristic-two additive character and all
its phase refinements together. -/
@[instance_reducible] def rescale {a : K} (ha : a ≠ 0) : System K where
  twice := twice
  c x := c (a*x)
  zero_c := by simp
  add_c x y := by rw [mul_add,c_add]
  nontrivial := by
    obtain ⟨x,hx⟩ := System.nontrivial (K:=K)
    exact ⟨x/a,by rw [mul_div_cancel₀ _ ha,hx]⟩
  q t x := q (a*t) x
  zero_q t := q_zero _
  add_q t x y := by
    rw [q_add,show a*t*x*y=a*(t*x*y) by ring]

lemma normalize_system (K : Type) [Field K] [Fintype K] [DecidableEq K] [System K] :
    ∃ s : System K, @Canonical K _ s := by
  obtain ⟨b,hb⟩ := duality (f:=fun x : K => c (x^2))
    (by simp) (fun x y => by rw [CharTwo.add_sq,c_add])
  have hn : b ≠ 0 := by
    rintro rfl
    obtain ⟨x,hx⟩ := System.nontrivial (K:=K)
    obtain ⟨y,rfl⟩ := sq_bij.surjective x
    rw [hb,zero_mul,c_zero] at hx
    norm_num at hx
  refine ⟨rescale (pow_ne_zero 2 hn),?_⟩
  refine @Canonical.mk K _ (rescale (pow_ne_zero 2 hn)) ?_
  intro x
  change c (b^2*x^2) = c (b^2*x)
  rw [←mul_pow,hb,←mul_assoc,←sq]

/-- The classical number-theoretic input is used only in odd degrees ≥ 5. -/
def RangeTheorem : Prop :=
  ∀ (E : Type) [Field E] [Fintype E] [DecidableEq E] [System E] [Canonical E]
    (m : ℕ), Odd m → 5 ≤ m → Fintype.card E = 2^m → RangeInput E

theorem odd_flat (input : RangeTheorem) {m : ℕ} (ho : Odd m) (hm : 5 ≤ m)
    (he : Fintype.card K = 2^m) : FlatNegative K := by
  let previous : System K := inferInstance
  obtain ⟨s,hs⟩ := normalize_system K
  have h : @FlatNegative K _ _ s := by
    obtain ⟨ρ,_,hp⟩ := odd_character ho hm he (input K m ho hm he)
    exact ⟨psi ρ,psi_unit ρ,hp,psi_flat ρ⟩
  exact @FlatNegative.lift K K _ _ _ _ s previous _ _ h (RingHom.id K)

theorem from_odd_divisor (input : RangeTheorem) {m n : ℕ} (ho : Odd m)
    (hm : 5 ≤ m) (hd : m ∣ n) (he : Fintype.card K = 2^n) :
    FlatNegative K := by
  have h : Fintype.card (GF m) = 2^m := by
    rw [←Nat.card_eq_fintype_card,GaloisField.card 2 m (by omega)]
  obtain ⟨j⟩ := inclusion h he hd
  exact (odd_flat input ho hm h).lift j

/-- A flat-on-support witness exists outside the two small exceptional
degrees in this construction. No impossibility claim is made there. -/
theorem flat_cases (input : RangeTheorem) {n : ℕ} (hn : 4 ≤ n) (hs : n≠6)
    (he : Fintype.card K = 2^n) : FlatNegative K := by
  by_cases h : 4 ∣ n
  · exact flat_negative_four_dvd he h
  by_cases h1 : 2 ∣ n
  · exact from_odd_divisor (m:=n/2) input (by rw [Nat.odd_iff];omega)
      (by omega) (by rw [show n/2 ∣ n ↔ ∃ z, n = n/2 * z from Iff.rfl];exact ⟨2,by omega⟩) he
  exact odd_flat input (by rw [Nat.odd_iff];omega) (by omega) he

theorem all_negative_of_range (input : RangeTheorem) {n : ℕ}
    (hn : 3 ≤ n) (he : Fintype.card K = 2^n) : Negative K := by
  by_cases h3 : n=3
  · exact negative_of_card_eight (by rw [he,h3]; decide)
  by_cases h6 : n=6
  · exact negative_of_card_sixtyfour (by rw [he,h6];decide)
  exact (flat_cases input (by omega) h6 he).negative

lemma two_zero (hc : Fintype.card K = 2) {v : Vec K} (hv : UnitState v) : T v = 0 := by
  have hn : nz K = {1} := by
    symm
    refine eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_nz.mpr one_ne_zero)) ?_
    simp [nz,card_erase_of_mem,hc]
  have hg : good K = ∅ := by simp [good,hn]
  have e := terms hv
  simp only [s3,hg,sum_empty,sum_const_zero,s2,s4,hn,sum_singleton,←pow_mul] at e
  norm_num at e
  linarith

lemma four_nonneg (hc : Fintype.card K = 4) {v : Vec K} (hv : UnitState v) : 0 ≤ T v := by
  obtain ⟨j⟩ := inclusion (K:=F4) (a:=2) (b:=2) hc (by decide +kernel) dvd_rfl
  have t := Four.variance_bound (unit j hv)
  have e := correction_eq (lift j v)
  have r : ratio K F4=1 := by rw [ratio,F4.dimension,dim,hc];norm_num
  rw [total,r,sub_self,zero_div,zero_mul,add_zero,one_mul] at e
  linarith


end Spread.NT
