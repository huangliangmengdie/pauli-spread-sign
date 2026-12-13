module

public import Spread.Overlap
public import Spread.OddUnconditional

/-! In degree 2 modulo 4, a large cubic orbit would force the
difference energy to be both above and below half the total energy. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset

lemma diff_small {q V : ℝ} (hq : 1024 ≤ q)
    (h : q*(2+V)/4 + offsetU q*q + q/2*offsetU q^2 ≤
      allowance q (q+1) (meanU q) (meanU q^2/4)) :
    V < energyB q 1/2 := by
  have p : 0 < q := by linarith
  have m : 0 < q+1 := by linarith
  have eq : allowance q (q+1) (meanU q) (meanU q^2/4) =
      q*(2+((q-4)*(q-2)^2/(2*(q+1))))/4 + offsetU q*q + q/2*offsetU q^2 := by
    unfold allowance meanU offsetU
    field_simp;ring
  rw [eq] at h
  have e : V ≤ (q-4)*(q-2)^2/(2*(q+1)) := by
    apply le_of_mul_le_mul_left _ p
    linarith
  apply e.trans_lt
  rw [div_lt_iff₀ (by positivity)]
  unfold energyB
  nlinarith

lemma diff_large {q P I V : ℝ} (hq : 1024 ≤ q) (hp : 47*q^2/52 < P)
    (hi : 3*I-P ≤ q^2/4) (hv : 4/3*(P-I)-2*(energyB q 1-P) ≤ V) :
    energyB q 1/2 < V := by
  unfold energyB at *
  linarith

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [System K] [Canonical K] [Twist K]

lemma torus_even_limit (hq : 1024 ≤ dim K) (hc : c (1:K)=1)
    (hu : powU K ≤ meanU (dim K)^2/4) : diffB K < energyB (dim K) 1/2 := by
  apply diff_small hq
  have e := allowance_mono (M_pos K).le (q:=dim K) (A:=meanU (dim K)) hu
  rw [offset_torus,hc,one_mul,one_mul] at e
  have p := other_energy (K:=K)
  unfold M at e
  linarith

lemma torus_four (hb : Even (Fintype.card K)) (h3 : Fintype.card K % 3 = 1)
    (hu : NonnegativeU K) : powU K ≤ meanU (dim K)^2/4 := by
  rw [←torus_mean (K:=K)]
  apply orbit_four (torus_sym hb) hu (torus_odd hb)
  intro x e
  have h := torus_dvd x
  rw [e] at h
  omega

omit [Twist K] in
lemma split_cubic_limit (hb : Even (Fintype.card K)) (hc : c (1:K)=1)
    {θ : MC K} (ht : orderOf θ=3) (hs : NonnegativeS K)
    (h5 : ∀ ρ : MC K, orderOf ρ ≠ 5) :
    powS K ≤ capS (meanS (dim K) 1) (2*splitW θ) := by
  let _ := cyclicMC K
  have p := third_orbit_bound (split_sym hb) hs (split_odd hb) ht h5
  rw [split_mean,hc] at p
  exact p

theorem even_balance {n : ℕ} (hn : 10 ≤ n) (heven : Even n) (h4 : ¬4 ∣ n)
    (he : Fintype.card K = 2^n) (hs : NonnegativeS K) (hu : NonnegativeU K) : False := by
  have hq : 1024 ≤ dim K := by
    rw [dim,he]
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have hb : Even (Fintype.card K) := he ▸ card_even (by omega : 1 ≤ n)
  have h3 : Fintype.card K % 3 = 1 := he ▸ mod_even heven
  have hc := positive_one h3
  obtain ⟨θ,ht⟩ := third_exists h3
  have t := torus_four hb h3 hu
  have a := split_cubic_limit hb hc ht hs (no_five h4 he)
  have p := joint_bound a t
  rw [hc] at p
  have hx := cubic_mass_forced hq (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hs θ)) p
  have hp := cubeMass_lower hq hx
  rw [←P_formula ht hq hc] at hp
  have b := diff_estimate θ
  rw [hc] at b
  exact (diff_large hq hp (I_bound ht hq hc hs) b).not_ge (torus_even_limit hq hc t).le

theorem even_candidate {n : ℕ} (hn : 10 ≤ n) (heven : Even n) (h4 : ¬4 ∣ n)
    (he : Fintype.card K = 2^n) : Candidate K :=
  select_candidate (even_balance hn heven h4 he)

omit [Canonical K] [Twist K] in
theorem binary_even {n : ℕ} (hn : 10 ≤ n) (heven : Even n) (h4 : ¬4 ∣ n)
    (he : Fintype.card K = 2^n) : Negative K := by
  apply denormalize
  intro s hc ht
  exact (even_candidate hn heven h4 he).negative

end Spread.NT
