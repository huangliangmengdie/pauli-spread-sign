module

public import Spread.ThirdRoots
public import Mathlib.NumberTheory.JacobiSum.Basic

/-! Jacobi sums bound the mass where two neighboring elements are
both cubes. The trivial and inverse character cases must be separated. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset
open scoped ComplexConjugate

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [System K]

omit [DecidableEq K] in
lemma jacobi_bound (ρ : MC K) {θ : MC K} (ht : θ ≠ 1) :
    (jacobiSum ρ θ).re ≤ Real.sqrt (dim K) := by
  have hsmall : (-1:ℂ).re ≤ Real.sqrt (dim K) := by
    norm_num;exact le_trans (by norm_num : (-1:ℝ) ≤ 0) (Real.sqrt_nonneg _)
  by_cases hρ : ρ=1
  · rw [hρ,jacobiSum_one_nontrivial ht]
    exact hsmall
  by_cases hm : ρ*θ=1
  · have e : θ=ρ⁻¹ := (eq_inv_iff_mul_eq_one.mpr ((mul_comm θ ρ).trans hm))
    rw [e,jacobiSum_nontrivial_inv hρ,CharTwo.neg_eq 1,map_one]
    exact hsmall
  have h : ringChar ℂ ≠ ringChar K := by
    let := char_two K
    rw [ringChar.eq_zero,ringChar.eq K 2];decide
  have e := jacobiSum_mul_jacobiSum_inv h hρ ht hm
  have g : jacobiSum ρ⁻¹ θ⁻¹ = conj (jacobiSum ρ θ) := by
    simp only [jacobiSum,dual_inv,map_sum,map_mul]
  rw [g,Complex.mul_conj,←show (dim K:ℂ)=(Fintype.card K:ℂ) by simp [dim]] at e
  apply (Complex.re_le_norm _).trans
  rw [Complex.norm_def,Complex.ofReal_injective e]

omit [System K] [Fintype K] [DecidableEq K] in
lemma cubic_val {θ : MC K} (ht : orderOf θ=3) {x : K} (hx : x ≠ 0) : (θ x)^3=1 := by
  rw [←MulChar.pow_apply' θ (by decide : (3:ℕ) ≠ 0),third_pow ht,
    MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)]

open scoped Classical in
def cube (θ : MC K) (x : K) : ℝ := if θ x=1 then 1 else 0

omit [System K] [Fintype K] [DecidableEq K] in
lemma cube_identity {θ : MC K} (ht : orderOf θ=3) (x : K) :
    3*(cube θ x:ℂ) = (1:MC K) x + θ x + θ⁻¹ x := by
  classical
  by_cases hx : x=0
  · simp [cube,hx,MulChar.map_zero]
  have e : θ⁻¹=θ^2 := by
    rw [inv_eq_iff_mul_eq_one,mul_comm,←pow_succ]
    exact third_pow ht
  rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr hx),e,
    MulChar.pow_apply' θ (by decide : (2:ℕ) ≠ 0),cube]
  by_cases h : θ x=1
  · simp [h];ring
  rw [ite_eq_right h,Complex.ofReal_zero,mul_zero]
  symm
  apply (mul_eq_zero.mp (show (θ x-1)*(1+θ x+(θ x)^2)=0 by
    linear_combination cubic_val ht hx)).resolve_left (sub_ne_zero.mpr h)

omit [System K] [DecidableEq K] in
lemma cube_pair {θ : MC K} (ht : orderOf θ=3) {x : K} (hx : x ≠ 0) :
    2*(θ x).re = 3*cube θ x-1 := by
  have e := cube_identity ht x
  rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr hx),dual_inv] at e
  have b := congrArg Complex.re e
  simp only [Complex.add_re,Complex.one_re,Complex.conj_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at b
  norm_num at b
  linarith

def avgChar (θ ρ : MC K) := ∑ x, conj (ρ x) * (cube θ x:ℂ)
def adjChar (θ ρ : MC K) := ∑ x, conj (ρ x) * (cube θ x:ℂ) * θ (x+1)

omit [System K] in
lemma avg_eval {θ : MC K} (ht : orderOf θ=3) (ρ : MC K) :
    3*avgChar θ ρ = ((if 1=ρ then (N K:ℂ) else 0) +
      (if θ=ρ then (N K:ℂ) else 0) + (if θ⁻¹=ρ then (N K:ℂ) else 0)) := by
  rw [avgChar,mul_sum]
  simp only [mul_left_comm (3:ℂ),cube_identity ht,mul_add,sum_add_distrib,dual_ortho,orderS]

omit [DecidableEq K] in
lemma adj_eval {θ : MC K} (ht : orderOf θ=3) (ρ : MC K) :
    3*adjChar θ ρ = jacobiSum ρ⁻¹ θ + jacobiSum (ρ⁻¹*θ) θ + jacobiSum (ρ⁻¹*θ⁻¹) θ := by
  rw [adjChar,mul_sum]
  have a : jacobiSum ρ⁻¹ θ = jacobiSum (ρ⁻¹*1) θ := by rw [mul_one]
  rw [a]
  simp only [jacobiSum,←sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [show 1-x=x+1 by rw [sub_eq_add_neg,CharTwo.neg_eq,add_comm],
    mul_left_comm (3:ℂ) _ (θ (x+1))]
  simp only [MulChar.mul_apply,dual_inv]
  have e := cube_identity ht x
  rw [dual_inv] at e
  linear_combination conj (ρ x)*θ (x+1)*e

omit [DecidableEq K] in
lemma adj_bound {θ : MC K} (ht : orderOf θ=3) (ρ : MC K) :
    (adjChar θ ρ).re ≤ Real.sqrt (dim K) := by
  have a := congrArg Complex.re (adj_eval ht ρ)
  norm_num [Complex.mul_re] at a
  have h := third_ne ht
  linarith [jacobi_bound ρ⁻¹ h,jacobi_bound (ρ⁻¹*θ) h,jacobi_bound (ρ⁻¹*θ⁻¹) h]

end Spread.NT
