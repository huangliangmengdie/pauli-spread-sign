module

public import Spread.EvenUnconditional

/-! Exact sign threshold for the finite-field Pauli spread in every
binary dimension. The proof is unconditional, including odd degrees. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset Restriction Binary

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [System K]

theorem all_negative {n : ℕ} (hn : 3 ≤ n) (he : Fintype.card K = 2^n) :
    Negative K := by
  by_cases h : 4 ∣ n
  · exact (flat_negative_four_dvd he h).negative
  by_cases ho : Odd n
  · exact binary_odd ho hn he
  by_cases h6 : n=6
  · exact negative_of_card_sixtyfour (by rw [he,h6];decide)
  rw [Nat.odd_iff] at ho
  exact binary_even (by omega) (by rw [Nat.even_iff];omega) h he

theorem classify {n : ℕ} (hn : 1 ≤ n) (he : Fintype.card K = 2^n) :
    (∀ v : Vec K, UnitState v → 0 ≤ T v) ↔ n ≤ 2 := by
  constructor
  · intro h
    by_contra! h2
    obtain ⟨v,hv,hneg⟩ := all_negative h2 he
    exact hneg.not_ge (h v hv)
  intro h v hv
  rcases show n=1 ∨ n=2 by omega with e|e
  · rw [two_zero (by rw [he,e];decide) hv]
  exact four_nonneg (by rw [he,e];decide) hv

theorem boundary {n : ℕ} (hn : 1 ≤ n) (he : Fintype.card K = 2^n) :
    (∀ v : Vec K, UnitState v → G v ≤ D v) ↔ n ≤ 2 := by
  rw [←classify hn he]
  exact forall_congr' fun v => imp_congr_right fun _ => by
    constructor <;> intro h <;> linarith only [h,correction_eq v]

/-- Excludes every finite sum of real squares, even if arbitrary
functions of the normalized state are permitted. -/
theorem no_squares {n : ℕ} (hn : 3 ≤ n) (he : Fintype.card K = 2^n)
    {ι : Type} [Fintype ι] (f : ι → Vec K → ℝ) :
    ¬∀ v : Vec K, UnitState v → 2*T v = ∑ i, f i v ^ 2 := by
  intro h
  obtain ⟨v,hv,ht⟩ := all_negative hn he
  have h0 : 0 ≤ 2*T v := (h v hv).symm ▸ sum_nonneg (fun i _ => sq_nonneg (f i v))
  linarith

/-- In dimension four the concrete fifteen squares may be transported
to an arbitrary compatible row convention over a field of order four. -/
theorem transport_four (h : Fintype.card K = 4) :
    ∃ j : K →+* F4, ∀ v : Vec K, UnitState v → 2*T v = Four.squares15 (lift j v) := by
  obtain ⟨j⟩ := inclusion (K:=F4) (a:=2) (b:=2) h (by decide +kernel) dvd_rfl
  refine ⟨j,fun v hv => ?_⟩
  have e := Four.certificate (unit j hv)
  rw [total,show ratio K F4 = 1 by rw [ratio,F4.dimension,dim,h];norm_num,sub_self,zero_div,
    zero_mul,add_zero,one_mul] at e
  exact e

theorem binary_sign {n : ℕ} (hn : 1 ≤ n) :
    (∀ v : Vec (GF n), UnitState v → 0 ≤ T v) ↔ n ≤ 2 :=
  classify hn (by rw [←Nat.card_eq_fintype_card,GaloisField.card 2 n (by omega)])

end Spread.NT
