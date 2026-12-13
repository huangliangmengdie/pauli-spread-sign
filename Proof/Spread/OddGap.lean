module

public import Spread.Balance

/-! For odd n, the allowable Parseval mass of both groups together
is strictly too small. There is no range theorem in this argument. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset Tor

set_option maxHeartbeats 1600000 in
theorem odd_gap {q : ℝ} (hq : 8 ≤ q) :
    allowance q (q-1) (meanS q (-1)) (meanS q (-1)^2/6) +
    allowance q (q+1) (meanU q) (meanU q^2/2) < target q (-1) := by
  have hq0 : 0 < q := by linarith
  have hn : 0 < q-1 := by linarith
  have hm : 0 < q+1 := by linarith
  have h2 : 0 < q-2 := by linarith
  have h8 : 0 ≤ q-8 := by linarith
  rw [←sub_pos]
  have eq : target q (-1) -
      (allowance q (q-1) (meanS q (-1)) (meanS q (-1)^2/6) +
        allowance q (q+1) (meanU q) (meanU q^2/2)) =
      q^2*(q-2)*(75*(q-8)^3+1438*(q-8)^2+8937*(q-8)+18522)/(6*(q-1)^3*(q+1)) := by
    unfold target energyB offsetS offsetU allowance meanS meanU
    field_simp
    ring
  rw [eq]
  positivity

lemma mod_five {n : ℕ} (hn : ¬4 ∣ n) : ¬5 ∣ 2^n-1 := by
  have hpos : 0 < (2:ℕ)^n := by positivity
  have h : 2^4 ≡ 1 [MOD 5] := by decide
  have e := (h.pow (n/4)).mul_right (2^(n%4))
  rw [one_pow,one_mul,←pow_mul,←pow_add,Nat.div_add_mod] at e
  change 2^n % 5 = 2^(n%4) % 5 at e
  rcases show n%4=1 ∨ n%4=2 ∨ n%4=3 by omega with u|u|u <;>
    rw [u] at e <;> norm_num at e <;> omega

lemma card_even {n : ℕ} (hn : 1 ≤ n) : Even ((2:ℕ)^n) := by
  rw [show n=n-1+1 by omega,pow_succ,mul_two]
  exact ⟨_,rfl⟩

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [System K] [Canonical K] [Twist K]

def NonnegativeS (K : Type) [Field K] [Fintype K] [DecidableEq K] [System K] :=
  ∀ ρ : MC K, 0 ≤ splitW ρ

def NonnegativeU (K : Type) [Field K] [Fintype K] [DecidableEq K] [System K]
    [Canonical K] [Twist K] := ∀ ρ : TC K, 0 ≤ torusW ρ

omit [System K] [Canonical K] [Twist K] in
lemma no_five {n : ℕ} (hn : ¬4 ∣ n) (he : Fintype.card K = 2^n) (ρ : MC K) : orderOf ρ ≠ 5 := by
  intro h
  have d := split_dvd ρ
  rw [h,he] at d
  exact mod_five hn d

theorem odd_balance {n : ℕ} (ho : Odd n) (hn : 3 ≤ n) (he : Fintype.card K = 2^n)
    (hs : NonnegativeS K) (hu : NonnegativeU K) : False := by
  have hb : Even (Fintype.card K) := he ▸ card_even (by omega : 1 ≤ n)
  have h3 : Fintype.card K % 3 = 2 := by rw [he];exact mod_card ho
  have h5 : ¬4 ∣ n := by rw [Nat.odd_iff] at ho;omega
  have hq : 8 ≤ dim K := by
    rw [dim,he]
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have a : powS K ≤ meanS (dim K) (c (1:K))^2/6 := by
    rw [←split_mean]
    apply orbit_six (split_sym hb) hs (split_odd hb) _ (no_five h5 he)
    intro ρ e
    have h := split_dvd ρ
    rw [e] at h;omega
  have b : powU K ≤ meanU (dim K)^2/2 := by
    rw [←torus_mean (K:=K)]
    exact orbit_two (torus_sym hb) hu (torus_odd hb)
  have p := joint_bound a b
  rw [minus_one h3] at p
  exact (odd_gap hq).not_ge p

end Spread.NT
