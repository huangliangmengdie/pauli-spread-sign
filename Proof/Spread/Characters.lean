module

public import Spread.Multiplicative
public import Mathlib.NumberTheory.MulChar.Duality
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Orthogonality of the complex multiplicative characters, and the
transform of the contribution from all nontrivial characters. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset
open scoped ComplexConjugate

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

scoped instance mcFintype : Fintype (MC K) := Fintype.ofFinite _
scoped instance mcDecidable : DecidableEq (MC K) := Classical.decEq _
local instance roots {n : ℕ} [NeZero n] : HasEnoughRootsOfUnity ℂ n where
  prim := ⟨_,Complex.isPrimitiveRoot_exp n (NeZero.ne n)⟩
  cyc := rootsOfUnity.isCyclic ℂ n

lemma mc_count : (Fintype.card (MC K):ℂ) = (N K:ℂ) := by
  have e := MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity K ℂ
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_units] at e
  rw [e, Nat.cast_sub (Fintype.one_lt_card.le)]
  simp [N,dim]

lemma mc_sum (x : K) :
    ∑ ρ : MC K, ρ x = if x=1 then (N K:ℂ) else 0 := by
  by_cases h : x=1
  · simp [h,mc_count]
  obtain ⟨ρ,hρ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity K ℂ h
  have e := Equiv.sum_comp (Equiv.mulLeft ρ) (fun χ => χ x)
  change (∑ χ : MC K, (ρ*χ) x) = ∑ χ : MC K, χ x at e
  simp only [MulChar.mul_apply,←mul_sum] at e
  rw [ite_eq_right h]
  exact (mul_eq_zero.mp (show (ρ x-1)*∑ χ : MC K, χ x=0 by
    rw [sub_mul,one_mul,e,sub_self])).resolve_left (sub_ne_zero.mpr hρ)

lemma mc_orth {x : K} (hx : x ≠ 0) (y : K) :
    (∑ ρ : MC K, conj (ρ x) * ρ y) = if y=x then (N K:ℂ) else 0 := by
  simp only [bar_rho,←map_mul,mc_sum,inv_mul_eq_one₀ hx,eq_comm (a:=x) (b:=y)]

def mcNontrivial (K : Type) [Field K] [Fintype K] : Finset (MC K) :=
  univ.erase 1

omit [DecidableEq K] in
@[simp] lemma mc_mem (ρ : MC K) : ρ ∈ mcNontrivial K ↔ ρ ≠ 1 := by simp [mcNontrivial]

lemma mc_nontriv {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    (∑ ρ ∈ mcNontrivial K, conj (ρ x)*ρ y) =
      (if y=x then (N K:ℂ) else 0) - 1 := by
  rw [mcNontrivial,sum_erase_eq_sub (mem_univ _),mc_orth hx,
    MulChar.one_apply (isUnit_iff_ne_zero.mpr hx),MulChar.one_apply (isUnit_iff_ne_zero.mpr hy)]
  simp

lemma mc_nontriv_one {x : K} (hx : x ≠ 0) :
    (∑ ρ ∈ mcNontrivial K, conj (ρ x)) =
      (if 1=x then (N K:ℂ) else 0) - 1 := by
  simpa using mc_nontriv hx one_ne_zero

variable [System K]

def mellin (ρ : MC K) : ℂ := ∑ m ∈ nz K, ρ m * (surface m:ℂ)

lemma moments_of_chars {x : K} (hx : x ≠ 0) :
    (∑ ρ ∈ mcNontrivial K, conj (ρ x)*mellin ρ) =
      (N K:ℂ) * (surface x:ℂ) - ∑ m ∈ nz K, (surface m:ℂ) := by
  unfold mellin
  simp only [mul_sum,←mul_assoc]
  rw [sum_comm]
  have s (m : K) (hm : m ∈ nz K) :
      (∑ ρ ∈ mcNontrivial K, conj (ρ x)*ρ m*(surface m:ℂ)) =
      (if m=x then (N K:ℂ) * (surface m:ℂ) else 0) - surface m := by
    rw [←sum_mul,mc_nontriv hx (mem_nz.mp hm),sub_mul,one_mul,ite_mul_off]
  rw [sum_congr rfl s,sum_sub_distrib,sum_ite_eq',ite_eq_left (mem_nz.mpr hx)]

end Spread.NT
