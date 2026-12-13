module

public import Spread.Extension
public import Spread.Sixteen
public import Spread.Small
public import Spread.Counter
public import Spread.Existence

/-! Unconditional families of counterexamples. The theorem about exponents
divisible by four is independent of all number-theoretic estimates. -/
@[expose] public section
noncomputable section
namespace Spread
open Restriction

lemma binary_char (E : Type) [Field E] [System E] : CharP E 2 := by
  apply (CharP.charP_iff_prime_eq_zero Nat.prime_two).2
  rw [Nat.cast_ofNat,one_add_one_eq_two.symm,twice]

lemma inclusion {E K : Type} [Field E] [Field K] [Fintype E] [Fintype K]
    [System E] [System K] {a b : ℕ}
    (he : Fintype.card E = 2^a) (hk : Fintype.card K = 2^b) (hd : a ∣ b) :
    Nonempty (E →+* K) := by
  let _ := binary_char E
  let _ := binary_char K
  let _ := ZMod.algebra E 2
  let _ := ZMod.algebra K 2
  have e := Module.card_eq_pow_finrank (K := ZMod 2) (V := E)
  have k := Module.card_eq_pow_finrank (K := ZMod 2) (V := K)
  rw [ZMod.card,he,Nat.pow_right_inj (by decide : 1 < 2)] at e
  rw [ZMod.card,hk,Nat.pow_right_inj (by decide : 1 < 2)] at k
  rw [e,k] at hd
  obtain ⟨j⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hd
  exact ⟨j.toRingHom⟩

def Negative (K : Type) [Field K] [Fintype K] [System K] :=
  ∃ v : Vec K, UnitState v ∧ T v < 0
def FlatNegative (K : Type) [Field K] [Fintype K] [System K] :=
  ∃ v : Vec K, UnitState v ∧ T v < 0 ∧ variance (r v none) = 0

variable {E K : Type} [Field E] [Field K] [Fintype E] [Fintype K]
    [System E] [System K] [DecidableEq E] [DecidableEq K]

theorem FlatNegative.lift (h : FlatNegative E) (j : E →+* K) : FlatNegative K := by
  obtain ⟨v,hv,ht,hf⟩ := h
  exact ⟨Restriction.lift j v, unit j hv, flat j v hf ht,
    by rw [vertical_variance,hf,mul_zero]⟩

omit [DecidableEq K] in
theorem FlatNegative.negative (h : FlatNegative K) : Negative K := by
  obtain ⟨v,hv,ht,_⟩ := h
  exact ⟨v,hv,ht⟩

theorem negative_of_card_eight (h : Fintype.card K = 8) : Negative K := by
  obtain ⟨j⟩ := inclusion (E:=F8) (a:=3) (b:=3) (by decide +kernel) h dvd_rfl
  refine ⟨lift j Eight.Counter.witness,unit j Eight.Counter.unit,?_⟩
  have hr : ratio F8 K = 1 := by
    rw [ratio,F8.dimension,dim,h]
    norm_num
  rw [total,hr,Eight.Counter.total]
  norm_num

theorem negative_of_card_sixtyfour (h : Fintype.card K = 64) : Negative K := by
  obtain ⟨j⟩ := inclusion (E:=F8) (a:=3) (b:=6) (by decide +kernel) h (by decide)
  refine ⟨lift j Eight.Small.witness,unit j Eight.Small.unit,?_⟩
  have hr : ratio F8 K = 8 := by
    rw [ratio,F8.dimension,dim,h]
    norm_num
  rw [total,hr,Eight.Small.total,Eight.Small.vertical_variance]
  norm_num

theorem flat_negative_four_dvd {n : ℕ}
    (h : Fintype.card K = 2^n) (hn : 4 ∣ n) : FlatNegative K := by
  obtain ⟨j⟩ := inclusion (E:=F16) (a:=4) (by decide +kernel) h hn
  have h16 : FlatNegative F16 :=
    ⟨Sixteen.witness,Sixteen.unit,by rw [Sixteen.total];norm_num,Sixteen.vertical_variance⟩
  exact h16.lift j

theorem Binary.four_dvd {n : ℕ} (hn : n ≠ 0) (hd : 4 ∣ n) :
    FlatNegative (Binary.GF n) := by
  apply flat_negative_four_dvd _ hd
  rw [←Nat.card_eq_fintype_card,GaloisField.card 2 n hn]

end Spread
