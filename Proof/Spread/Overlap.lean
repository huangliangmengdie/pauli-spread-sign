module

public import Spread.CubeMass

/-! Compare the cube mass before and after k ↦ k/(k+1).
The part sent outside the cubes has a disjoint translate of equal mass
under k ↦ k+1. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [System K]
variable (θ : MC K)

def mark (θ : MC K) (k : K) := cube θ (phi k) * (1 - cube θ k)

omit [System K] [Fintype K] [DecidableEq K] in
lemma mark_pos (k : K) : 0 ≤ mark θ k := by
  classical
  unfold mark cube
  split_ifs <;> norm_num

omit [System K] [DecidableEq K] in
lemma cube_flip (k : K) : cube θ (flip k) = cube θ (phi k) := by
  rw [show flip k=(phi k)⁻¹ by rw [flip,phi,inv_div],cube_inv]

lemma mark_flip {k : K} (hk : k ∈ good K) :
    mark θ (flip k) = cube θ k * (1-cube θ (phi k)) := by
  rw [mark,cube_flip,←cube_flip θ (flip k),flip_flip hk]

lemma mark_disjoint {k : K} (hk : k ∈ good K) : mark θ k + mark θ (flip k) ≤ 1 := by
  classical
  rw [mark_flip θ hk,mark]
  unfold cube
  split_ifs <;> norm_num

lemma mark_shift {k : K} (hk : k ∈ good K) :
    mark θ (flip k) + mark θ (flip (k+1)) ≤ 1 - cube θ (phi k) := by
  classical
  have p : phi (k+1) = flip k := by rw [phi,add_twice,flip]
  rw [mark_flip θ hk,mark_flip θ (plus_good hk),p,cube_flip]
  have e : θ k=1 → θ (k+1)=1 → θ (phi k)=1 := by
    intro a b
    rw [phi,div_eq_mul_inv,map_mul,←bar_rho,a,b,map_one,one_mul]
  unfold cube
  split_ifs <;> norm_num
  grind

def massV (θ : MC K) := ∑ k ∈ good K, mark θ (flip k) * bend k^2

lemma massU : ∑ k ∈ good K, mark θ k * bend k^2 = Pmass θ - Imass θ := by
  rw [Pmass,Imass,←sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by unfold mark;ring

lemma mass_exchange : (∑ k ∈ good K, mark θ k * bend (flip k)^2) = massV θ := by
  rw [←flip_sum (fun k => mark θ k*bend (flip k)^2)]
  exact sum_congr rfl fun _ hk => by rw [flip_flip hk]

lemma diff_lower :
    4/3 * (Pmass θ-Imass θ) - 4*massV θ ≤ diffB K := by
  let f (k : K) := mark θ k * (bend k-bend (flip k))^2
  have h : 4/3*(Pmass θ-Imass θ)-4*massV θ ≤ 2 * ∑ k ∈ good K, f k := by
    rw [←massU,←mass_exchange,mul_sum,mul_sum,mul_sum,←sum_sub_distrib]
    refine sum_le_sum fun k _ => ?_
    unfold f
    linear_combination (2/3)*mul_nonneg (mark_pos θ k) (sq_nonneg (bend k-3*bend (flip k)))
  apply h.trans
  rw [two_mul]
  conv_lhs =>
    arg 2
    rw [←flip_sum f]
  rw [←sum_add_distrib]
  refine sum_le_sum fun k hk => ?_
  unfold f
  rw [flip_flip hk,sub_sq_comm (bend (flip k)) (bend k),←add_mul]
  exact mul_le_of_le_one_left (sq_nonneg _) (mark_disjoint θ hk)

variable [Canonical K]

lemma massV_bound :
    2 * massV θ ≤ energyB (dim K) (c (1:K)) - Pmass θ := by
  rw [two_mul,massV]
  conv_lhs =>
    arg 2
    rw [←shift_good (fun k => mark θ (flip k)*bend k^2)]
  rw [←sum_add_distrib,←bend_energy,Pmass,←sum_sub_distrib]
  refine sum_le_sum fun k hk => ?_
  rw [bend_symm hk,←add_mul]
  simpa only [sub_mul,one_mul,mul_comm (cube θ (phi k))] using
    mul_le_mul_of_nonneg_right (mark_shift θ hk) (sq_nonneg (bend k))

theorem diff_estimate :
    4/3*(Pmass θ-Imass θ)-2*(energyB (dim K) (c (1:K))-Pmass θ) ≤ diffB K := by
  linarith [diff_lower θ,massV_bound θ]

end Spread.NT
