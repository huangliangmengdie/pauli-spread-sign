module

public import Spread.Triple

/-! Summing over slopes leaves an Artin--Schreier equation in the ratio
t. Removing the forbidden ratios 0 and 1 gives three diagonal terms. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [System K]
variable (f : Vec K)

def block3 (t z : K) :=
  (c ((1+t+t^2)*z):ℂ) * fourier f z *
    fourier f (z*t^2) * fourier f (z*(1+t)^2)

def blocks := ∑ t ∈ good K, ∑ z, block3 f t z

def amp (u v w : K) := f u * f v * f w
def condition (t u v w : K) := (v+w+1)*t^2 + t + (u+w+1)
def point (t z u v w : K) := (c (condition t u v w * z):ℂ) * amp f u v w

omit [DecidableEq K] in
lemma packet_expand (t z : K) :
    block3 f t z = ∑ u, ∑ v, ∑ w, point f t z u v w := by
  unfold block3 fourier
  simp only [sum_mul,mul_sum]
  conv_lhs =>
    rw [sum_comm]
    arg 2; ext
    rw [sum_comm]
  conv_lhs =>
    rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  have e : condition t u v w * z =
      (1+t+t^2)*z + z*u + (z*t^2)*v + (z*(1+t)^2)*w := by
    unfold condition
    bin_ring
  simp only [point,amp,e,c_add,Complex.ofReal_mul]
  ring

omit [System K] [Field K] [DecidableEq K] in
lemma pass {A : Type} (s : Finset A) (f : A → K → K → K → ℂ) :
    (∑ a ∈ s, ∑ u, ∑ v, ∑ w, f a u v w) = ∑ u, ∑ v, ∑ w, ∑ a ∈ s, f a u v w := by
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_comm

def hits (u v w : K) : ℝ :=
  ∑ t ∈ good K, if condition t u v w=0 then 1 else 0

lemma point_sum (t u v w : K) :
    ∑ z, point f t z u v w =
      (dim K:ℂ) * (if condition t u v w=0 then (1:ℝ) else 0) * amp f u v w := by
  simp only [point,←sum_mul,←Complex.ofReal_sum,c_sum]
  split <;> simp

lemma packets_condition :
    blocks f = (dim K:ℂ) * ∑ u, ∑ v, ∑ w, (hits u v w:ℂ)*amp f u v w := by
  unfold blocks
  simp only [packet_expand,pass univ (point f _)]
  rw [pass (good K) (fun t u v w => ∑ z, point f t z u v w)]
  simp only [hits,point_sum,Complex.ofReal_sum,mul_sum,sum_mul,mul_assoc]

variable [Canonical K]

omit [Fintype K] [DecidableEq K] in
lemma phase_face (u v w : K) :
    c ((v+w+1)*(u+w+1))=c (face u v w) := by
  rw [show (v+w+1)*(u+w+1)=face u v w+(w^2+w) by unfold face;bin_ring,
    c_add,AS_char,mul_one]

lemma hits_formula (u v w : K) : hits u v w =
    1 + c (face u v w) - (if w=v+1 then 1 else 0) -
      (if w=u+1 then 1 else 0) - (if v=u+1 then 1 else 0) := by
  have e : v+w+1+1=u+w+1 ↔ v=u+1 := by
    rw [add_twice,add_right_comm u w 1,add_left_inj]
  have h (a : K) : a+w+1=0 ↔ w=a+1 := by
    rw [show a+w+1=w+(a+1) by ring,add_iff]
  rw [hits]
  unfold condition
  rw [count_good,phase_face]
  simp only [h,e]

lemma packets_formula :
    blocks f = (dim K:ℂ) * ∑ u, ∑ v, ∑ w,
      (amp f u v w + (c (face u v w):ℂ)*amp f u v w -
        (if w=v+1 then amp f u v w else 0) -
        (if w=u+1 then amp f u v w else 0) -
        (if v=u+1 then amp f u v w else 0)) := by
  rw [packets_condition]
  simp only [hits_formula,Complex.ofReal_sub,Complex.ofReal_add,apply_ite Complex.ofReal,
    Complex.ofReal_one,Complex.ofReal_zero,sub_mul,add_mul,one_mul,ite_mul_off]

omit [Field K] [System K] [DecidableEq K] [Canonical K] in
lemma amp_sum (hf : ∑ x, f x = -1) :
    ∑ u, ∑ v, ∑ w, amp f u v w = -1 := by
  simp only [amp,←mul_sum,←sum_mul,hf]
  ring

variable {d : ℂ} (hc : ∑ x, f x * f (x+1) = d)
include hc in
omit [System K] [Canonical K] in
lemma diag1 (hf : ∑ x, f x = -1) :
    (∑ u, ∑ v, ∑ w, if w=v+1 then amp f u v w else 0) = -d := by
  simp only [Fintype.sum_ite_eq',amp,mul_assoc,←mul_sum,hc,←sum_mul,hf]
  ring
include hc in
omit [System K] [Canonical K] in
lemma diag2 (hf : ∑ x, f x = -1) :
    (∑ u, ∑ v, ∑ w, if w=u+1 then amp f u v w else 0) = -d := by
  simp only [Fintype.sum_ite_eq',amp,←sum_mul,←mul_sum,hf,mul_neg_one,neg_mul,
    sum_neg_distrib,hc]
include hc in
omit [System K] [Canonical K] in
lemma diag3 (hf : ∑ x, f x = -1) :
    (∑ u, ∑ v, ∑ w, if v=u+1 then amp f u v w else 0) = -d := by
  have e (u : K) : (∑ v, ∑ w, if v=u+1 then amp f u v w else 0) =
      ∑ w, amp f u (u+1) w := by rw [sum_comm];simp
  simp only [e]
  simp only [amp,←mul_sum,hf,mul_neg_one,sum_neg_distrib,hc]

include hc in
theorem blocks_formula (hf : ∑ x, f x = -1) :
    blocks f = (dim K:ℂ)*(3*d-1+∑ u, ∑ v, ∑ w, (c (face u v w):ℂ)*amp f u v w) := by
  rw [packets_formula]
  simp only [sum_sub_distrib,sum_add_distrib,amp_sum f hf,diag1 f hc hf,diag2 f hc hf,diag3 f hc hf]
  ring

end Spread.NT
