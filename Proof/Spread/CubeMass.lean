module

public import Spread.CubeTest

/-! Two restrictions of the signed Kloosterman data. P is the square
mass where the ratio is a cube, I the part where both factors are cubes. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [System K]
variable {θ : MC K}

def Pmass (θ : MC K) := ∑ k ∈ good K, bend k ^ 2 * cube θ (phi k)
def Imass (θ : MC K) := ∑ k ∈ good K, bend k ^ 2 * cube θ (phi k) * cube θ k

omit [System K] [DecidableEq K] in
lemma cube_inv (θ : MC K) (k : K) : cube θ k⁻¹ = cube θ k := by
  classical
  have e : θ k⁻¹ = (θ k)⁻¹ := by rw [←bar_rho,←dual_inv,MulChar.inv_apply_eq_inv']
  simp [cube,e]

lemma P_sum (θ : MC K) :
    ∑ m, Y m * cube θ m = artificial (dim K) + Pmass θ := by
  rw [split_good,←g_change (fun m => Y m*cube θ m)]
  have a : Y (0:K) = 0 := by simp [Y]
  have b : Y (1:K) = artificial (dim K) := by simp [Y]
  have d : cube θ 1 = 1 := by simp [cube]
  rw [a,b,d,mul_one,zero_mul,zero_add]
  exact congrArg (_ + ·) (sum_congr rfl fun k hk => by rw [Y_phi hk])

lemma I_sum (ht : orderOf θ=3) :
    2*(∑ m, Y m*cube θ m*(θ (m+1)).re) = 3*Imass θ-Pmass θ := by
  rw [split_good,←g_change (fun m => Y m*cube θ m*(θ (m+1)).re)]
  have a : Y (0:K) = 0 := by simp [Y]
  rw [a,zero_mul,zero_mul,zero_add,twice,MulChar.map_zero,Complex.zero_re,mul_zero,zero_add]
  rw [Imass,Pmass,mul_sum,mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun k hk => ?_
  have hn : phi k + 1 ≠ 0 := by rw [phi_shift hk];exact inv_ne_zero (mem_good.mp hk).1
  rw [Y_phi hk,mul_left_comm (2:ℝ),cube_pair ht hn,phi_shift hk,cube_inv]
  ring

variable [Canonical K]

theorem P_formula (ht : orderOf θ=3) (hq : 1024 ≤ dim K) (hc : c (1:K)=1) :
    Pmass θ = cubeMass (dim K) (2*splitW θ) := by
  have e := cube_average_real ht (Y_synth hq hc)
  rw [P_sum,supplement,supplement,supplement,ite_eq_left rfl,
    ite_eq_right (third_ne ht),ite_eq_right (inv_ne_one.mpr (third_ne ht)),split_rule.at_one,
    split_rule.inv] at e
  unfold cubeMass
  unfold N at e
  linear_combination e

theorem I_bound (ht : orderOf θ=3) (hq : 1024 ≤ dim K) (hc : c (1:K)=1)
    (hs : NonnegativeS K) :
    3*Imass θ-Pmass θ ≤ dim K ^ 2/4 := by
  have e := translated_upper ht (Y_synth hq hc) (supplement_pos hq hs)
  rw [show Y (1:K)=artificial (dim K) by simp [Y]] at e
  rw [←I_sum ht]
  apply le_trans _ (artificial_limit hq)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left e (by norm_num)

end Spread.NT
