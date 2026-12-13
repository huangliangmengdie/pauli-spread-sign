module

public import Spread.Rule

/-! Equal-weight orbits for inversion and Frobenius. The six entries
are indexed by 4 ± 1, 4 ± 2 and 4 ± 4 so all exponents are natural. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset
variable {G : Type} [CommGroup G]

structure SymWeight (w : G → ℝ) : Prop where
  one : w 1 = 0
  inv : ∀ x, w x⁻¹ = w x
  sq : ∀ x, w (x^2) = w x

def places : Finset ℕ := {0,2,3,5,6,8}
def arc (x : G) (i : ℕ) := x^i / x^4

lemma places_eq {w : G → ℝ} (h : SymWeight w) (x : G) {i : ℕ} (hi : i ∈ places) :
    w (arc x i) = w x := by
  have a : w (x^4) = w x := by rw [show (4:ℕ)=2*2 by decide,pow_mul,h.sq,h.sq]
  simp only [places,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [arc,pow_zero,one_div,h.inv,a]
  · rw [arc,←inv_div, h.inv,div_eq_mul_inv,←pow_sub x (by decide : 2 ≤ 4)]
    exact h.sq x
  · rw [arc,←inv_div, h.inv,div_eq_mul_inv,←pow_sub x (by decide : 3 ≤ 4)]
    simp
  · rw [arc,div_eq_mul_inv,←pow_sub x (by decide : 4 ≤ 5)]
    simp
  · rw [arc,div_eq_mul_inv,←pow_sub x (by decide : 4 ≤ 6)]
    exact h.sq x
  · rw [arc,div_eq_mul_inv,←pow_sub x (by decide : 4 ≤ 8)]
    exact a

lemma arc_eq {x : G} {i j : ℕ} (e : arc x i = arc x j) (h : i ≤ j) :
    orderOf x ∣ j-i := by
  have ee : x^i=x^j := by simp only [arc,div_eq_mul_inv] at e;exact mul_right_cancel e
  exact (Nat.modEq_iff_dvd' h).mp (pow_eq_pow_iff_modEq.mp ee)

lemma arc_small {x : G} (s : Finset ℕ) (d : ℕ) (hd : d < orderOf x)
    (h : ∀ i ∈ s, ∀ j ∈ s, j-i ≤ d) : Set.InjOn (arc x) ↑s := by
  intro i hi j hj e
  rcases le_total i j with l|l
  · have t := Nat.eq_zero_of_dvd_of_lt (arc_eq e l) (lt_of_le_of_lt (h i hi j hj) hd)
    omega
  have t := Nat.eq_zero_of_dvd_of_lt (arc_eq e.symm l) (lt_of_le_of_lt (h j hj i hi) hd)
  omega

lemma arc_six {x : G} (ho : Odd (orderOf x)) (hx : 7 ≤ orderOf x) :
    Set.InjOn (arc x) ↑places := by
  by_cases h : 8 < orderOf x
  · exact arc_small places 8 h (by decide +kernel)
  have p : orderOf x = 7 := by rw [Nat.odd_iff] at ho;omega
  have q : ∀ i ∈ places, ∀ j ∈ places, 7 ∣ j-i → 7 ∣ i-j → i=j := by decide +kernel
  intro i hi j hj e
  apply q i hi j hj
  · rcases le_total i j with l|l
    · rw [←p];exact arc_eq e l
    rw [Nat.sub_eq_zero_of_le l];exact dvd_zero 7
  rcases le_total j i with l|l
  · rw [←p];exact arc_eq e.symm l
  rw [Nat.sub_eq_zero_of_le l];exact dvd_zero 7

variable [Fintype G] [DecidableEq G] {w : G → ℝ}

lemma orbit_bound (h : SymWeight w) (hn : ∀ x, 0 ≤ w x)
    (s : Finset ℕ) (hs : s ⊆ places)
    (hi : ∀ x, w x ≠ 0 → Set.InjOn (arc x) ↑s) :
    ↑s.card * (∑ x, w x ^ 2) ≤ (∑ x, w x)^2 := by
  have p (x : G) : (s.card:ℝ) * w x ≤ ∑ y, w y := by
    by_cases e : w x=0
    · rw [e,mul_zero];exact sum_nonneg fun i _ => hn i
    have t : ∑ y ∈ s.image (arc x), w y ≤ ∑ y, w y :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hn i)
    rw [sum_image (hi x e),sum_congr rfl (fun _ hk => places_eq h x (hs hk)),sum_const,
      nsmul_eq_mul] at t
    exact t
  rw [mul_sum,sq, mul_sum]
  exact sum_le_sum fun i _ => by
    rw [sq,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (p i) (hn i)

lemma orbit_two (h : SymWeight w) (hn : ∀ x, 0 ≤ w x)
    (ho : ∀ x : G, Odd (orderOf x)) :
    ∑ x, w x ^ 2 ≤ (∑ x, w x)^2/2 := by
  have t := orbit_bound h hn {3,5} (by decide +kernel) (by
    intro x hx
    have ne : orderOf x ≠ 1 := by rw [Ne,orderOf_eq_one_iff];rintro rfl;exact hx h.one
    have a := Nat.odd_iff.mp (ho x)
    exact arc_small _ 2 (by omega) (by decide +kernel))
  norm_num at t
  linarith

lemma orbit_four (h : SymWeight w) (hn : ∀ x, 0 ≤ w x)
    (ho : ∀ x : G, Odd (orderOf x)) (h3 : ∀ x : G, orderOf x ≠ 3) :
    ∑ x, w x ^ 2 ≤ (∑ x, w x)^2/4 := by
  have t := orbit_bound h hn {2,3,5,6} (by decide +kernel) (by
    intro x hx
    have ne : orderOf x ≠ 1 := by rw [Ne,orderOf_eq_one_iff];rintro rfl;exact hx h.one
    have a := Nat.odd_iff.mp (ho x)
    have b := h3 x
    exact arc_small _ 4 (by omega) (by decide +kernel))
  norm_num at t
  linarith

lemma orbit_six (h : SymWeight w) (hn : ∀ x, 0 ≤ w x)
    (ho : ∀ x : G, Odd (orderOf x)) (h3 : ∀ x : G, orderOf x = 3 → w x = 0)
    (h5 : ∀ x : G, orderOf x ≠ 5) :
    ∑ x, w x ^ 2 ≤ (∑ x, w x)^2/6 := by
  have t := orbit_bound h hn places (subset_refl _) (by
    intro x hx
    have ne : orderOf x ≠ 1 := by rw [Ne,orderOf_eq_one_iff];rintro rfl;exact hx h.one
    have a := Nat.odd_iff.mp (ho x)
    have b := mt (h3 x) hx
    have d := h5 x
    exact arc_six (ho x) (by omega))
  rw [show places.card=6 by decide +kernel,Nat.cast_ofNat] at t
  linarith

end Spread.NT
