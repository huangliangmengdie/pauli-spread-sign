module

public import Spread.TorusSurface

/-! Parseval on the whole additive group ties the two surfaces together.
The shifted version controls a fractional-linear involution on K. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [System K] [Canonical K]

def spectrumX (w : K) := if w=0 then (-1:ℝ) else bend (w⁻¹) - 1

lemma X_transform (h : K) : X h = walsh spectrumX h := by
  have z : specM (0:K) = dim K-1 := by
    simp only [specM,zero_mul,add_zero,one_ne_zero,ite_false,one_pow,div_one,twice,c_zero,
      nz_const,mul_one]
  have p (w : K) (hw : w ∈ nz K) : specM w = spectrumX w := by
    have hn := mem_nz.mp hw
    rw [evalM hn,spectrumX,ite_eq_right hn,bend,one_div,show (1+w)/w^4=(w⁻¹)^3*(w⁻¹+1)
      by field_simp]
  rw [X,expandM,split_zero,walsh,split_zero,mul_zero,c_zero,z,
    show spectrumX (0:K) = -1 by simp [spectrumX],
    sum_congr rfl (fun w hw => congrArg (c (h*w) * ·) (p w hw))]
  ring

lemma bend_sum : ∑ k ∈ nz K, bend k = 1 := by
  have e := X_transform (0:K)
  have p (w : K) (hw : w ∈ nz K) : spectrumX w = bend (w⁻¹) - 1 :=
    ite_eq_right (mem_nz.mp hw)
  simp only [X_zero,walsh,zero_mul,c_zero,one_mul] at e
  rw [split_zero,sum_congr rfl p,sum_sub_distrib,nz_const,inv_nz,
    show spectrumX (0:K) = -1 by simp [spectrumX]] at e
  linarith

omit [Canonical K] in
lemma bend_one : bend (1:K) = -c (1:K) := by simp [bend]

lemma spectrumX_energy :
    ∑ w : K, spectrumX w ^ 2 = energyB (dim K) (c (1:K)) + N K := by
  have h (w : K) (hw : w ∈ nz K) :
      spectrumX w ^ 2 = bend (w⁻¹)^2 - 2 * bend (w⁻¹) + 1 := by
    rw [spectrumX,ite_eq_right (mem_nz.mp hw)];ring
  rw [split_zero,sum_congr rfl h,sum_add_distrib,sum_sub_distrib,
    inv_nz (fun w : K => bend w ^ 2),←mul_sum,inv_nz,bend_sum,nz_const,split_one,bend_one,
    neg_sq,c_sq,bend_energy,show spectrumX (0:K) = -1 by simp [spectrumX]]
  unfold N;ring

lemma X_energy : ∑ h : K, X h ^ 2 =
    dim K * (energyB (dim K) (c (1:K))+N K) := by
  simp only [X_transform,sq,walsh_dot,←spectrumX_energy]

variable [Twist K]

lemma conjugate_artin (f : K → ℝ) :
    ∑ k, f (Q k) = ∑ y, (1-c y)*f y := by
  unfold Q
  rw [sum_artin (fun y => f (y+nu)),
    ←shift nu (fun y => (1+c y)*f (y+nu))]
  simp only [add_twice,c_add,trace_nu,mul_neg_one,sub_eq_add_neg]

theorem joint_energy :
    (∑ k ∈ good K, X (k^2+k)^2) + (∑ k : K, X (Q k)^2) =
      2*(dim K * energyB (dim K) (c (1:K)) + N K) := by
  have h : (∑ k : K, X (k^2+k)^2) + (∑ k : K, X (Q k)^2) =
      2*∑ y : K, X y^2 := by
    rw [sum_artin (fun y => X y ^ 2),conjugate_artin (fun y => X y ^ 2),←sum_add_distrib,
      mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [X_energy,split_good,zero_pow (by decide : 2 ≠ 0),add_zero,one_pow,twice,X_zero] at h
  unfold N at *
  linarith

end Spread.NT
