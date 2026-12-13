module

public import Spread.Characters
public import Spread.SurfaceMean

/-! A nonnegative trigonometric weight selects just three Fourier
coefficients. This turns a single large Kloosterman value into a
strictly negative value of the signed functional. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset
open scoped ComplexConjugate
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [System K]

def baseTerm (K : Type) [Fintype K] :=
  -dim K*((dim K)^3 - 9*(dim K)^2 + 19*dim K - 1)

/-- The state calculation supplies this identity with f(ρ)=2 N³ T(ψρ). -/
def Expansion (f : MC K → ℝ) := ∀ ρ : MC K, ρ ≠ 1 →
  (f ρ : ℂ) = (baseTerm K:ℂ) + (dim K:ℂ) * N K * mellin ρ

def component (f : MC K → ℝ) (x : K) :=
  ∑ ρ ∈ mcNontrivial K, (ρ x).re * f ρ

omit [System K] [DecidableEq K] in
lemma component_one (f : MC K → ℝ) :
    component f 1 = ∑ ρ ∈ mcNontrivial K, f ρ := by simp [component]

lemma component_formula {f : MC K → ℝ} (hf : Expansion f) {x : K} (hx : x ≠ 0) :
    component f x =
      ((if 1=x then N K else 0) - 1) * baseTerm K +
        dim K * N K * (N K * surface x - ∑ m ∈ nz K, surface m) := by
  let z : ℂ := ∑ ρ ∈ mcNontrivial K, conj (ρ x) * (f ρ:ℂ)
  have q : z =
      ((if 1=x then (N K:ℂ) else 0) - 1) * baseTerm K +
        (dim K:ℂ) * N K * ((N K:ℂ) * surface x - ∑ m ∈ nz K, (surface m:ℂ)) := by
    have p (ρ : MC K) (hρ : ρ ∈ mcNontrivial K) :
        conj (ρ x) * (f ρ:ℂ) =
          conj (ρ x)*baseTerm K + (dim K:ℂ)*N K*(conj (ρ x)*mellin ρ) := by
      rw [hf ρ (mc_mem ρ |>.mp hρ)]
      ring
    unfold z
    rw [sum_congr rfl p,sum_add_distrib,←sum_mul,←mul_sum,moments_of_chars hx,mc_nontriv_one hx]
  have q' := congrArg Complex.re q
  by_cases e : 1=x <;>
    simpa [e,component,z,Complex.re_sum,Complex.mul_re,Complex.mul_im,Complex.im_sum]
      using q'

def trig (x : K) (ρ : MC K) := Complex.normSq (1+ρ x+ρ x^2)

omit [System K] [DecidableEq K] in
lemma trig_eq {x : K} (hx : x ≠ 0) (ρ : MC K) :
    trig x ρ = 3 + 4*(ρ x).re + 2*(ρ (x^2)).re := by
  have h := rho_square ρ hx
  apply Complex.ofReal_injective
  rw [trig,Complex.normSq_eq_conj_mul_self,map_pow]
  push_cast
  rw [Complex.re_eq_add_conj,Complex.re_eq_add_conj]
  simp only [map_add,map_pow,map_one]
  linear_combination (2+ρ x+conj (ρ x)+ρ x*conj (ρ x))*h

omit [System K] [DecidableEq K] in
lemma weighted (f : MC K → ℝ) {x : K} (hx : x ≠ 0) :
    (∑ ρ ∈ mcNontrivial K, trig x ρ*f ρ) =
      3*component f 1 + 4*component f x + 2*component f (x^2) := by
  simp only [trig_eq hx,map_one,Complex.one_re,one_mul,component,add_mul,mul_assoc,sum_add_distrib,←mul_sum]

omit [System K] in
lemma phi_ne_one {k : K} (hk : k ∈ good K) : (k+1)/k ≠ 1 := by
  rw [ne_eq,div_eq_one_iff_eq (mem_good.mp hk).1,add_eq_left]
  exact one_ne_zero

variable [Canonical K]

set_option maxHeartbeats 800000 in
theorem weighted_formula {f : MC K → ℝ} (hf : Expansion f) (hc : c (1:K) = -1)
    {k : K} (hk : k ∈ good K) :
    (∑ ρ ∈ mcNontrivial K, trig ((k+1)/k) ρ*f ρ) =
      3*dim K*(-2*(N K)^2*kl (k^3*(k+1))^2+
        5*(dim K)^3-27*(dim K)^2+50*dim K+2) := by
  have ne := phi_ne hk
  unfold phi at ne
  have e := Ne.symm (phi_ne_one hk)
  have e' : 1 ≠ ((k+1)/k)^2 := by
    rw [ne_eq,eq_comm,sq_eq_one_iff,CharTwo.neg_eq,or_self]
    exact e.symm
  rw [weighted f ne,component_formula hf one_ne_zero,component_formula hf ne,
    component_formula hf (pow_ne_zero 2 ne),surface_total,surface_one,surface_sq hk,
    surface_square hk,hc,ite_eq_left rfl,ite_eq_right e,ite_eq_right e']
  unfold N baseTerm
  ring

theorem select_negative {f : MC K → ℝ} (hf : Expansion f) (hc : c (1:K) = -1)
    (hd : 5 ≤ dim K) {k : K} (hk : k ∈ good K)
    (hl : 5*dim K ≤ 2*kl (k^3*(k+1))^2) :
    ∃ ρ : MC K, ρ ≠ 1 ∧ f ρ < 0 := by
  by_contra! h
  have s : 0 ≤ ∑ ρ ∈ mcNontrivial K, trig ((k+1)/k) ρ*f ρ :=
    sum_nonneg fun ρ hρ => mul_nonneg (Complex.normSq_nonneg _) (h ρ ((mc_mem ρ).mp hρ))
  rw [weighted_formula hf hc hk] at s
  have hn := nonneg_of_mul_nonneg_right s (mul_pos (by norm_num) (dim_pos K))
  have p := mul_le_mul_of_nonneg_left hl (sq_nonneg (N K))
  unfold N at hn p
  nlinarith [mul_nonneg (sub_nonneg.mpr hd) (dim_pos K).le]

end Spread.NT
