module

public import Spread.Surface
public import Mathlib.NumberTheory.MulChar.Lemmas

/-! Complex multiplicative characters, extended by zero, and the quotient
g(u)=ρ((u+1)/u). We never identify the trivial character with the constant
function at zero. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset
open scoped ComplexConjugate

abbrev MC (K : Type) [Field K] := MulChar K ℂ
def N (K : Type) [Fintype K] := dim K-1

lemma N_pos (K : Type) [Field K] [Fintype K] : 0 < N K := by
  rw [N,sub_pos,dim]
  exact_mod_cast Fintype.one_lt_card

lemma N_ne (K : Type) [Field K] [Fintype K] : N K ≠ 0 := (N_pos K).ne'
lemma N_neC (K : Type) [Field K] [Fintype K] : (N K:ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (N_ne K)
lemma dim_neC (K : Type) [Field K] [Fintype K] : (dim K:ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (dim_ne K)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

lemma nz_constC (a : ℂ) : ∑ _ ∈ nz K, a = (N K:ℂ)*a := by
  have h : ((nz K).card:ℝ) = N K := by
    simpa [N] using nz_const (K:=K) 1
  have e := congrArg Complex.ofReal h
  simpa [Complex.ofReal_natCast] using congrArg (· * a) e

lemma good_constC (a : ℂ) : ∑ _ ∈ good K, a = ((N K:ℂ)-1)*a := by
  have h := split_one (fun _ : K => a)
  rw [nz_constC] at h
  linear_combination -h

variable (ρ : MC K)
omit [DecidableEq K] in
lemma bar_rho (u : K) : conj (ρ u) = ρ (u⁻¹) := by
  rw [←Complex.star_def,MulChar.star_apply',MulChar.inv_apply,Ring.inverse_eq_inv]

omit [DecidableEq K] in
lemma rho_square {x : K} (hx : x ≠ 0) : ρ x * conj (ρ x) = 1 := by
  rw [bar_rho,←map_mul,mul_inv_cancel₀ hx,map_one]

omit [DecidableEq K] in
lemma rho_norm {x : K} (hx : x ≠ 0) : Complex.normSq (ρ x) = 1 := by
  apply Complex.ofReal_injective
  rw [←Complex.mul_conj,rho_square ρ hx];rfl

lemma rho_sum_nz {ρ : MC K} (hρ : ρ ≠ 1) : ∑ x ∈ nz K, ρ x = 0 := by
  rw [nz_sum ρ (ρ.map_zero),MulChar.sum_eq_zero_of_ne_one hρ]

lemma rho_sum {ρ : MC K} (hρ : ρ ≠ 1) : ∑ x ∈ good K, ρ x = -1 := by
  have h := rho_sum_nz hρ
  rw [split_one,map_one] at h
  linear_combination h

variable [System K]

lemma rho_sum_sq {ρ : MC K} (hρ : ρ ≠ 1) :
    ∑ x ∈ good K, ρ x ^ 2 = -1 := by
  simp_rw [←map_pow,sq_good ρ,rho_sum hρ]

def g (u : K) := ρ (phi u)

omit [Fintype K] [DecidableEq K] [System K] in
@[simp] lemma g_zero : g ρ 0=0 := by simp [g,phi,MulChar.map_zero]
omit [Fintype K] [DecidableEq K] in
@[simp] lemma g_one : g ρ 1=0 := by simp [g,phi,MulChar.map_zero]

omit [DecidableEq K] in
lemma g_flip (u : K) : g ρ (u+1) = conj (g ρ u) := by
  simp only [g,bar_rho,phi,add_twice,inv_div]

lemma g_norm {u : K} (hu : u ∈ good K) : Complex.normSq (g ρ u)=1 :=
  rho_norm ρ (phi_ne hu)

lemma g_sum {ρ : MC K} (hρ : ρ ≠ 1) : ∑ x, g ρ x = -1 := by
  have h (x : K) (hx : x ∈ good K) : g ρ x = ρ (x⁻¹+1) := by
    have h0 := (mem_good.mp hx).1
    unfold g phi
    congr 1
    field_simp
    ring
  rw [←good_sum _ (g_zero ρ) (g_one ρ),sum_congr rfl h,inv_good (fun x => ρ (x+1)),
    shift_good ρ,rho_sum hρ]

lemma g_energy : ∑ u, Complex.normSq (g ρ u) = N K-1 := by
  rw [split_good,sum_congr rfl (fun u hu => g_norm ρ hu),good_const]
  simp [N]
  ring

lemma g_cross : ∑ x, g ρ x*g ρ (x+1) = (N K:ℂ)-1 := by
  simp only [g_flip,Complex.mul_conj,←Complex.ofReal_sum,g_energy]
  simp

lemma g_cross' : ∑ x, g ρ (x+1)*g ρ x = (N K:ℂ)-1 := by
  simp_rw [mul_comm (g ρ (_+1)),g_cross]

end Spread.NT
