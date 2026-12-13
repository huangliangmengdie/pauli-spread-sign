module

public import Spread.Variance
public import Spread.Multiplicative

/-! Remove the identity Pauli observable from each moment, and parametrize
ordered triples of distinct nonzero labels by a scale and a ratio. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [System K]

def s2 (f : RealVec K) := ∑ x ∈ nz K, (f x)^2
def s4 (f : RealVec K) := ∑ x ∈ nz K, (f x)^4
def s3 (f : RealVec K) :=
  ∑ x ∈ nz K, ∑ t ∈ good K, f x*f (x*t)*f (x*(1+t))

omit [System K] in
lemma second_split {f : RealVec K} (hf : f 0=1) :
    second f = 1+s2 f := by rw [second,split_zero,hf,one_pow];rfl

omit [System K] in
lemma magic_split {f : RealVec K} (hf : f 0=1) :
    magic f = s2 f-s4 f := by
  rw [magic,split_zero,hf,one_pow,sub_self,mul_zero,zero_add]
  simp only [mul_sub,mul_one,sum_sub_distrib,s2,s4,←pow_add]

lemma third_split {f : RealVec K} (hf : f 0=1) :
    third f = 1+3*s2 f+s3 f := by
  have e (x : K) (hx : x ∈ nz K) :
      (∑ y, f x*f y*f (x+y)) =
      2*f x^2+∑ t ∈ good K, f x*f (x*t)*f (x*(1+t)) := by
    rw [←scale (mem_nz.mp hx) (fun y => f x*f y*f (x+y)),
      split_good,mul_zero,hf,mul_one,add_zero,mul_one,twice,hf]
    simp only [mul_add,mul_one]
    ring
  have z : (∑ y, f 0*f y*f (0+y)) = 1+s2 f := by
    simp only [hf,one_mul,zero_add,←sq]
    exact second_split hf
  rw [third,split_zero,z,sum_congr rfl e,sum_add_distrib,←mul_sum]
  unfold s2 s3; ring

lemma row_split {f : RealVec K} (hf : f 0=1) :
    2*correction f = s3 f - s2 f ^ 2 + s4 f := by
  rw [correction,variance,second_split hf,third_split hf,magic_split hf]
  ring

lemma terms {v : Vec K} (hv : UnitState v) :
    2*T v = (∑ b, s3 (r v b)) - (∑ b, s2 (r v b)^2) + ∑ b, s4 (r v b) := by
  simp only [T,mul_sum,row_split (f:=r v _) ((r_zero v _).trans hv),
    sum_add_distrib,sum_sub_distrib]

end Spread.NT
