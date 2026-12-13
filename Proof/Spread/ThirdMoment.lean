module

public import Spread.Packet
public import Spread.Characters

/-! The multiplicative character sum in the third Pauli moment. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [System K]

lemma character_sum (ρ : MC K) :
    (∑ u, ∑ v, ∑ w, (c (face u v w):ℂ)*amp (g ρ) u v w) = mellin ρ := by
  let f (m u v w : K) : ℂ := ρ m *
    (if phi u * phi v * phi w=m then (c (face u v w):ℂ) else 0)
  have e : mellin ρ =
      ∑ m ∈ nz K, ∑ u ∈ good K, ∑ v ∈ good K, ∑ w ∈ good K, f m u v w := by
    simp only [mellin,surface,layer,Complex.ofReal_sum,mul_sum,f,
      apply_ite Complex.ofReal,Complex.ofReal_zero]
  rw [e]
  have step (u : K) (hu : u ∈ good K) (v : K) (hv : v ∈ good K)
      (w : K) (hw : w ∈ good K) :
      (c (face u v w):ℂ)*amp (g ρ) u v w = ∑ m ∈ nz K, f m u v w := by
    unfold f
    simp only [mul_ite,mul_zero,sum_ite_eq,ite_eq_left (mem_nz.mpr
      (mul_ne_zero (mul_ne_zero (phi_ne hu) (phi_ne hv)) (phi_ne hw))),map_mul,amp,g]
    ring
  rw [←good_sum (fun u => ∑ v, ∑ w, (c (face u v w):ℂ)*amp (g ρ) u v w)
    (by simp [amp]) (by simp [amp]),sum_comm (s:=nz K)]
  refine sum_congr rfl fun u hu => ?_
  rw [←good_sum (fun v => ∑ w, (c (face u v w):ℂ)*amp (g ρ) u v w)
    (by simp [amp]) (by simp [amp]),sum_comm (s:=nz K)]
  refine sum_congr rfl fun v hv => ?_
  rw [←good_sum (fun w => (c (face u v w):ℂ)*amp (g ρ) u v w)
    (by simp [amp]) (by simp [amp]),sum_comm (s:=nz K)]
  exact sum_congr rfl (step u hu v hv)

variable {ρ : MC K}

variable [Canonical K]

theorem packets_eq (hρ : ρ ≠ 1) :
    packets ρ = (dim K:ℂ)*(3*(N K:ℂ)-4+mellin ρ) := by
  change blocks (g ρ) = _
  rw [blocks_formula (g ρ) (g_cross ρ) (g_sum hρ),character_sum]
  ring

theorem third_exact (hρ : ρ ≠ 1) :
    ((↑(∑ b, s3 (r (psi ρ) b)):ℂ)) =
      ((dim K:ℂ)*(3*(N K:ℂ)-4+mellin ρ)-((N K:ℂ)-1))/(N K:ℂ)^2 := by
  rw [s3_all,packets_eq hρ]

end Spread.NT
