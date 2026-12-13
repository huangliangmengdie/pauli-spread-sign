module

public import Spread.OddGap

/-! Cubic characters form the only exceptional orbit in the split
ensemble in degree 2 modulo 4. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset

section Groups
variable {G : Type} [CommGroup G] {θ : G}

lemma third_ne (he : orderOf θ = 3) : θ ≠ 1 := by
  rw [Ne,←orderOf_eq_one_iff,he];decide
lemma third_pow (he : orderOf θ = 3) : θ^3 = 1 := he ▸ pow_orderOf_eq_one θ
lemma third_inv (he : orderOf θ = 3) : θ ≠ θ⁻¹ := by
  intro h
  have e : θ^2=1 := by rw [sq,←eq_inv_iff_mul_eq_one];exact h
  have d := orderOf_dvd_of_pow_eq_one e
  rw [he] at d;omega

variable [DecidableEq G]
def restW (w : G → ℝ) (x : G) := if x^3=1 then 0 else w x

lemma sym_rest {w : G → ℝ} (h : SymWeight w) (ho : ∀ x : G, Odd (orderOf x)) :
    SymWeight (restW w) := by
  refine ⟨by simp [restW],fun x => ?_,fun x => ?_⟩
  · simp only [restW,inv_pow,inv_eq_one,h.inv]
  rw [restW,restW,←pow_mul,mul_comm (2:ℕ) 3,pow_mul]
  simp only [odd_sq_one (ho (x^3)),h.sq]

variable [Fintype G] [IsCyclic G]
lemma third_filter (he : orderOf θ = 3) :
    univ.filter (fun x : G => x^3=1) = {1,θ,θ⁻¹} := by
  have n := third_ne he
  have m := third_inv he
  symm
  apply eq_of_subset_of_card_le
  · intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> simp [inv_pow,third_pow he]
  rw [show ({1,θ,θ⁻¹}:Finset G).card=3 by simp [Ne.symm n,n,m]]
  exact IsCyclic.card_pow_eq_one_le (by decide)

lemma rest_total {w : G → ℝ} (h : SymWeight w) (he : orderOf θ = 3) :
    ∑ x, restW w x = ∑ x, w x - 2*w θ := by
  have e (x : G) : restW w x = w x - if x^3=1 then w x else 0 := by
    unfold restW;split <;> ring
  simp only [e,sum_sub_distrib,←sum_filter,third_filter he]
  rw [sum_insert (by simp [Ne.symm (third_ne he),third_ne he]),
    sum_insert (by simpa using third_inv he),sum_singleton,h.one,h.inv]
  ring

lemma third_orbit_bound {w : G → ℝ} (h : SymWeight w) (hn : ∀ x, 0 ≤ w x)
    (ho : ∀ x : G, Odd (orderOf x)) (he : orderOf θ = 3)
    (h5 : ∀ x : G, orderOf x ≠ 5) :
    ∑ x, w x ^ 2 ≤ (2*w θ)^2/2 + (∑ x, w x - 2*w θ)^2/6 := by
  have hr : ∀ x, 0 ≤ restW w x := by intro x;unfold restW;split;exact le_rfl;exact hn x
  have e := orbit_six (sym_rest h ho) hr ho (fun x hx => ite_eq_left (third_pow hx)) h5
  have h2 : SymWeight (fun x => w x ^ 2) :=
    ⟨by simp [h.one],fun x => by rw [h.inv],fun x => by rw [h.sq]⟩
  have r (x : G) : restW w x ^ 2 = restW (fun y => w y ^ 2) x := by
    unfold restW; split <;> simp
  simp only [r,rest_total h2 he,rest_total h he] at e
  linarith

end Groups

attribute [local instance] roots
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

omit [DecidableEq K] in
lemma cyclicMC (K : Type) [Field K] [Fintype K] : IsCyclic (MC K) := by
  obtain ⟨e⟩ := MulChar.mulEquiv_units K ℂ
  exact isCyclic_of_surjective e.symm e.symm.surjective

lemma third_exists (he : Fintype.card K % 3 = 1) :
    ∃ θ : MC K, orderOf θ = 3 := by
  have h : 3 ∣ Fintype.card Kˣ := by rw [Fintype.card_units];omega
  obtain ⟨e⟩ := MulChar.mulEquiv_units K ℂ
  exact exists_prime_orderOf_dvd_card 3 ((Fintype.card_congr e.toEquiv).symm ▸ h)

variable [System K] [Canonical K]

lemma positive_one (he : Fintype.card K % 3 = 1) : c (1:K) = 1 := by
  have h : 3 ∣ Fintype.card Kˣ := by rw [Fintype.card_units];omega
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card 3 h
  have d : (x:K) ≠ 1 := fun e => third_ne hx (Units.ext e)
  have p : (x:K)^3=1 := by simpa using congrArg (fun z : Kˣ => (z:K)) (third_pow hx)
  have f : ((x:K)+1)*((x:K)^2+x+1)=0 := by
    rw [show ((x:K)+1)*((x:K)^2+x+1)=(x:K)^3+1 by bin_ring,p,twice]
  have y := add_iff.mp ((mul_eq_zero.mp f).resolve_left (mt add_iff.mp d))
  rw [←y,AS_char]

lemma mod_even {n : ℕ} (he : Even n) : (2:ℕ)^n % 3 = 1 := by
  obtain ⟨j,rfl⟩ := he
  have h : 2^2 ≡ 1 [MOD 3] := by decide
  have e := h.pow j
  rw [one_pow,←pow_mul,two_mul] at e
  exact e

end Spread.NT
