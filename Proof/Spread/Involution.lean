module

public import Spread.XEnergy

/-! The other coset measures the failure of bend to be invariant
under the projective involution k ↦ k/(k+1). -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [System K]

def flip (k : K) := k/(k+1)

lemma flip_plus {k : K} (hk : k ∈ good K) : flip k + 1 = 1/(k+1) := by
  have h := (mem_good.mp (plus_good hk)).1
  unfold flip;field_simp;bin_ring

lemma flip_good {k : K} (hk : k ∈ good K) : flip k ∈ good K := by
  have h := (mem_good.mp (plus_good hk)).1
  refine mem_good.mpr ⟨div_ne_zero (mem_good.mp hk).1 h,?_⟩
  rw [Ne,←add_iff,flip_plus hk]
  exact div_ne_zero one_ne_zero h

lemma flip_flip {k : K} (hk : k ∈ good K) : flip (flip k) = k := by
  have h := (mem_good.mp (plus_good hk)).1
  rw [flip,flip_plus hk,flip]
  field_simp

lemma flip_sum (f : K → ℝ) : ∑ k ∈ good K, f (flip k) = ∑ k ∈ good K, f k := by
  exact sum_nbij' flip flip (fun _ => flip_good) (fun _ => flip_good)
    (fun _ => flip_flip) (fun _ => flip_flip) (by intros;rfl)

def diffB (K : Type) [Field K] [Fintype K] [DecidableEq K] [System K] :=
  ∑ k ∈ good K, (bend k - bend (flip k)) ^ 2

def gapX (w : K) := spectrumX w - spectrumX (w+1)

lemma gapX_energy :
    ∑ w : K, gapX w ^ 2 = 2+diffB K := by
  have a (w : K) (hw : w ∈ good K) :
      gapX w ^ 2 = (bend w⁻¹ - bend (flip w⁻¹)) ^ 2 := by
    have wn := (mem_good.mp hw).1
    have wp := (mem_good.mp (plus_good hw)).1
    have e : flip w⁻¹ = (w+1)⁻¹ := by
      unfold flip
      rw [show w⁻¹+1=(w+1)/w by field_simp;ring]
      field_simp
    rw [gapX,spectrumX,spectrumX,ite_eq_right wn,ite_eq_right wp,e]
    ring
  have h0 : gapX (0:K) = c (1:K) := by simp [gapX,spectrumX,bend_one];ring
  have h1 : gapX (1:K) = -c (1:K) := by simp [gapX,spectrumX,bend_one]
  rw [split_good,sum_congr rfl a,inv_good (fun w => (bend w-bend (flip w))^2),
    h0,h1,neg_sq,c_sq,diffB]
  ring

variable [Canonical K] [Twist K]
theorem other_energy :
    2 * (∑ k : K, X (Q k)^2) = dim K*(2+diffB K) := by
  have g (h : K) : walsh gapX h = (1-c h)*X h := by
    rw [X_transform,sub_mul,one_mul]
    conv_lhs =>
      unfold walsh gapX
      simp only [mul_sub,sum_sub_distrib]
    change walsh spectrumX h - walsh (fun w => spectrumX (w+1)) h = _
    rw [walsh_shift,mul_one]
  have e := walsh_dot (gapX (K:=K)) gapX
  simp only [g,←sq] at e
  rw [gapX_energy] at e
  rw [←e,conjugate_artin (fun y => X y ^ 2),mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rcases sign y with he|he <;> rw [he] <;> ring

end Spread.NT
