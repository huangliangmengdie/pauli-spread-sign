module

public import Spread.CharacterKernels

/-! Compare the two additive spectra including their exceptional
coefficients at 0 and 1. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [System K]

lemma evalL {w : K} (hw : w ≠ 0) :
    specL w = c (1/w) * (kl ((1+w)^3/w^4) + if w=1 then dim K else 0) - c (1:K) := by
  let a := (1+w)/w^2
  let b := (1+w)^2/w^2
  let f (t : K) := c (1/w+(a*t+b/t))
  have e (t : K) (ht : t ≠ 0) :
      c ((t+1)/w+(1+((t+1)/w)^2)/t) = f t := by
    unfold f a b
    congr 1
    field_simp
    bin_ring
  have h : specL w = ∑ t ∈ good K, f t := by
    rw [specL,change_good hw (fun x t => c (x+(1+x^2)/t))]
    exact sum_congr rfl fun t ht => e t (mem_good.mp ht).1
  have m : ∑ t ∈ nz K, f t =
      c (1/w) * (kl ((1+w)^3/w^4) + if w=1 then dim K else 0) := by
    unfold f
    simp only [c_add (1/w),←mul_sum]
    rw [kl_any]
    have p : a*b = (1+w)^3/w^4 := by unfold a b;ring
    have g : (a=0 ∧ b=0) ↔ w=1 := by simp [a,b,hw,div_eq_zero_iff,show (1:K)=w ↔ w=1 from eq_comm]
    simp only [p,g]
  have e1 := e 1 one_ne_zero
  simp only [twice,zero_div,zero_pow (by decide : 2 ≠ 0),add_zero,div_one,zero_add] at e1
  rw [h,←m,split_one,←e1];ring

variable [Canonical K]

lemma evalM {w : K} (hw : w ≠ 0) :
    specM w = c (1/w) * kl ((1+w)/w^4) - 1 := by
  let a := 1/w^2
  let b := (1+w)/w^2
  let f (t : K) := c (1/w+(a*t^2+b/t^2))
  have e (t : K) (ht : t ≠ 0) :
      c ((t+1)/w+(t+1)/w/t^2) = f t := by
    have g : (t+1)/w+(t+1)/w/t^2 = 1/w+(t/w+1/(w*t))+1/(w*t^2) := by
      field_simp; ring
    rw [g,c_add,c_add (1/w),←frob (t/w+1/(w*t)),mul_assoc,←c_add,←c_add]
    unfold f a b
    congr 1
    field_simp
    bin_ring
  have h : specM w = ∑ t ∈ good K, f t := by
    rw [specM,change_good hw (fun x t => c (x+x/t^2))]
    exact sum_congr rfl fun t ht => e t (mem_good.mp ht).1
  have m : ∑ t ∈ nz K, f t = c (1/w) * kl ((1+w)/w^4) := by
    unfold f
    simp only [c_add (1/w),←mul_sum]
    rw [sq_nz (fun x => c (a*x+b/x)),kl_scaled (a:=a) (by simp [a,hw])]
    have p : a*b = (1+w)/w^4 := by unfold a b;ring
    rw [p]
  have e1 := e 1 one_ne_zero
  simp only [twice,zero_div,c_zero] at e1
  rw [h,←m,split_one,←e1];ring

lemma spec_diff (w : K) :
    specL w - specM w = (1-c (1:K)) +
      (if w=1 then dim K*c (1:K) else 0) +
      (if w=0 then dim K*(c (1:K)-1) else 0) := by
  by_cases hw : w=0
  · subst w
    have e (x : K) : c (x+(1+x^2)) = c (1:K) := by
      rw [show x+(1+x^2) = 1+(x^2+x) by ring,c_add,AS_char,mul_one]
    simp only [specL,specM,zero_mul,add_zero,one_pow,div_one,ite_eq_right one_ne_zero,
      ite_eq_right zero_ne_one,ite_true,e,twice,c_zero,nz_const]
    ring
  rw [evalL hw,evalM hw,ite_eq_right hw]
  have hz' := hz (1/w)
  rw [show (1/w)^3*(1/w+1) = (1+w)/w^4 by field_simp,
      show 1/w*(1/w+1)^3 = (1+w)^3/w^4 by field_simp] at hz'
  rw [hz']
  by_cases h : w=1
  · subst w; simp;ring
  rw [ite_eq_right h,ite_eq_right h]
  ring

theorem compare_spectra {h : K} (hh : h ≠ 0) (hc : c h = 1) :
    doubleL h - doubleM h = dim K * (2*c (1:K)-1) := by
  rw [expandL hh,expandM,←sum_sub_distrib]
  simp_rw [←mul_sub,spec_diff]
  have e (a : K) (x : ℝ) :
      (∑ w, c (h*w) * (if w=a then x else 0)) = c (h*a)*x := by
    simp [mul_ite]
  simp only [mul_add (c _),sum_add_distrib,e,mul_one,mul_zero,c_zero,hc]
  rw [←sum_mul,c_sum,ite_eq_right hh]
  ring

end Spread.NT
