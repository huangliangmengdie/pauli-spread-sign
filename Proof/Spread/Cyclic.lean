module

public import Spread.Carlitz

/-! A mod-three argument. The cyclic action on triples xyz=a leaves
only the diagonal triples. An order on the field is used solely to pick
one representative of each orbit. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [System K]

omit [System K] in
lemma cyclic_sum {a : K} (ha : a ≠ 0) (f : K → K → ℝ) :
    (∑ x ∈ nz K, ∑ y ∈ nz K, f y (a/(x*y))) =
      ∑ x ∈ nz K, ∑ y ∈ nz K, f x y := by
  rw [sum_comm]
  refine sum_congr rfl fun y hy => ?_
  have hn := mem_nz.mp hy
  rw [←div_nz (div_ne_zero ha hn) (f y)]
  simp only [div_div,mul_comm y]

def first3 (i j k : ℕ) : ℤ := if i ≤ j ∧ i < k then 1 else 0
lemma first_sum (i j k : ℕ) :
    first3 i j k + first3 j k i + first3 k i j =
      if i=j ∧ j=k then (0:ℤ) else 1 := by
  unfold first3
  split_ifs <;> omega

def rank (x : K) : ℕ := (Fintype.equivFin K x).val

omit [System K] [DecidableEq K] [Field K] in
lemma rank_eq (x y : K) : rank x = rank y ↔ x=y := by
  unfold rank
  rw [Fin.val_inj,Equiv.apply_eq_iff_eq]

def pick (a x y : K) : ℤ :=
  let z := a/(x*y)
  first3 (rank x) (rank y) (rank z) * (if c (x+y+z) = 1 then 1 else -1)

omit [DecidableEq K] in
lemma pick_val (a x y : K) :
    (pick a x y : ℝ) = (first3 (rank x) (rank y) (rank (a/(x*y))):ℝ) *
      c (x+y+a/(x*y)) := by
  unfold pick
  rcases sign (x+y+a/(x*y)) with h|h <;> norm_num [h]

omit [Fintype K] [DecidableEq K] [System K] in
lemma rotate {a x y : K} (ha : a≠0) (hx : x≠0) (hy : y≠0) :
    a/(y*(a/(x*y)))=x := by field_simp

lemma pick_cycle {a x y : K} (ha : a≠0) (hx : x≠0) (hy : y≠0) :
    (pick a x y:ℝ)+(pick a y (a/(x*y)):ℝ)+(pick a (a/(x*y)) x:ℝ) =
      c (x+y+a/(x*y)) -
      if x=y ∧ y=a/(x*y) then c (x+y+a/(x*y)) else 0 := by
  have e1 := rotate ha hx hy
  have e2 : a/(a/(x*y)*x)=y := by field_simp
  rw [pick_val,pick_val,pick_val,e1,e2,
    show y+a/(x*y)+x=x+y+a/(x*y) by ring,
    show a/(x*y)+x+y=x+y+a/(x*y) by ring,←add_mul,←add_mul,
    ←Int.cast_add,←Int.cast_add,first_sum]
  simp only [rank_eq]
  split <;> simp

variable [Canonical K]

omit [Fintype K] [DecidableEq K] in
lemma cube_inj (hc : c (1:K) = -1) : Function.Injective (fun x : K => x^3) := by
  intro x y h
  change x^3=y^3 at h
  by_cases h0 : y=0
  · simpa [h0] using h
  by_contra hn
  have p : (x+y)*(x^2+x*y+y^2)=0 := by
    rw [show (x+y)*(x^2+x*y+y^2) = x^3+y^3 by bin_ring,h,twice]
  have q := (mul_eq_zero.mp p).resolve_left (mt add_iff.mp hn)
  have e : (x/y)^2+x/y=1 := by
    rw [←add_iff,show (x/y)^2+x/y+1=(x^2+x*y+y^2)/y^2 by field_simp,q,zero_div]
  have b := AS_char (x/y)
  rw [e,hc] at b
  norm_num at b

omit [DecidableEq K] in
lemma cube_surj (hc : c (1:K) = -1) (a : K) : ∃ u : K, u^3=a :=
  (Finite.injective_iff_surjective.mp (cube_inj hc)) a

lemma diagonal_sum (hc : c (1:K) = -1) {u : K} (hu : u≠0) :
    (∑ x ∈ nz K, ∑ y ∈ nz K, if x=y ∧ y=u^3/(x*y) then c (x+y+u^3/(x*y)) else 0)
      = c u := by
  have f (x y : K) (hx : x ∈ nz K) (_ : y ∈ nz K) :
      (if x=y ∧ y=u^3/(x*y) then c (x+y+u^3/(x*y)) else 0) =
        if x=u then (if y=u then c u else 0) else 0 := by
    have h0 := mem_nz.mp hx
    by_cases e : x=y
    · subst y
      have p : x=u^3/(x*x) ↔ x=u := by
        rw [eq_div_iff (mul_ne_zero h0 h0),show x*(x*x)=x^3 by ring]
        exact (cube_inj hc).eq_iff
      by_cases h : x=u
      · subst x
        rw [show u^3/(u*u)=u by field_simp]
        simp
      simp only [p, h, and_false,ite_false]
    by_cases h : x=u
    · subst x; simp [e,Ne.symm e]
    simp [e,h]
  trans ∑ x ∈ nz K, ∑ y ∈ nz K, if x=u then (if y=u then c u else 0) else 0
  · exact sum_congr rfl fun x hx => sum_congr rfl fun y hy => f x y hx hy
  rw [sum_comm]
  simp [hu]

theorem mod_three (hc : c (1:K) = -1) {u : K} (hu : u≠0) :
    ∃ z : ℤ, kl (u^3)^2 - dim K = c u + 3*(z:ℝ) := by
  let a := u^3
  let f (x y : K) := (pick a x y:ℝ)
  have ha : a ≠ 0 := pow_ne_zero _ hu
  have e := cyclic_sum ha f
  have g := cyclic_sum ha (fun x y => f y (a/(x*y)))
  have p (x : K) (hx : x ∈ nz K) (y : K) (hy : y ∈ nz K) :=
    pick_cycle ha (mem_nz.mp hx) (mem_nz.mp hy)
  have h := sum_congr rfl (fun x hx => sum_congr rfl (fun y hy => p x hx y hy))
  have m : (∑ x ∈ nz K, ∑ y ∈ nz K, f (a/(x*y)) x) =
      ∑ x ∈ nz K, ∑ y ∈ nz K, f x y := by
    refine Eq.trans ?_ (g.trans e)
    refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    rw [rotate ha (mem_nz.mp hx) (mem_nz.mp hy)]
  simp only [sum_add_distrib,sum_sub_distrib] at h
  change (∑ x ∈ nz K, ∑ y ∈ nz K, f x y) + (∑ x ∈ nz K, ∑ y ∈ nz K, f y (a/(x*y))) +
    (∑ x ∈ nz K, ∑ y ∈ nz K, f (a/(x*y)) x) = kl2 a - _ at h
  rw [m,e,diagonal_sum hc hu] at h
  refine ⟨∑ x ∈ nz K, ∑ y ∈ nz K, pick a x y,?_⟩
  rw [carlitz ha]
  simp only [Int.cast_sum]
  change kl2 a = c u + 3*(∑ x ∈ nz K, ∑ y ∈ nz K, f x y)
  linarith

end Spread.NT
