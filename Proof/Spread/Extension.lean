module

public import Spread.Restriction

/-! Exact extension law for the signed correction. The vertical variance
is the only obstruction to purely linear scaling. -/
@[expose] public section
noncomputable section
namespace Spread.Restriction
open Finset

variable {E K : Type} [Field E] [Field K] [Fintype E] [Fintype K]
    [System E] [System K] [DecidableEq E] [DecidableEq K]

omit [Fintype K] [DecidableEq K] in
lemma index_add (j : E →+* K) (s t : K) : index j (s+t) = index j s + index j t := by
  have h (x : E) :
      c (index j (s+t)*x) = c ((index j s + index j t)*x) := by
    simp only [add_mul,c_add,←restrict]
  by_contra hn
  have e := c_pair (index j (s+t)) (index j s + index j t)
  rw [ite_eq_right hn] at e
  simp only [h,c_mul,sum_const,card_univ,nsmul_eq_mul,mul_one] at e
  exact dim_ne E e

variable (j : E →+* K) (v : Vec E)

lemma vertical_variance :
    variance (r (lift j v) none) = (ratio E K)^2 * variance (r v none) := by
  have h (x : K) :
      (∑ y : K, r v none (index j x) * r v none (index j y) *
        r v none (index j x + index j y)) =
      ratio E K * ∑ y : E, r v none (index j x) * r v none y *
        r v none (index j x + y) :=
    sum_index j (fun y => r v none (index j x) * r v none y * r v none (index j x + y))
  unfold variance third second
  simp only [ver,index_add,h,←mul_sum]
  rw [sum_index j (fun x => ∑ y, r v none x*r v none y*r v none (x+y)),
    sum_index j (fun x => (r v none x)^2)]
  ring

lemma vertical_magic : magic (r (lift j v) none) = ratio E K * magic (r v none) := by
  simp only [magic,ver]
  exact sum_index j (fun x => (r v none x)^2 * (1-(r v none x)^2))

omit [DecidableEq K] in
lemma on_square (t : K) (x : E) :
    (r (lift j v) (some t) (j x))^2 = (r v (some (index j t)) x)^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,Complex.ofReal_pow,on,mul_pow,twist_square,one_mul]

omit [DecidableEq K] in
lemma on_triple (t : K) (x y : E) :
    r (lift j v) (some t) (j x) * r (lift j v) (some t) (j y) *
      r (lift j v) (some t) (j x + j y) =
    r v (some (index j t)) x * r v (some (index j t)) y *
      r v (some (index j t)) (x+y) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul,←map_add,on,twist_mul]
  generalize r v (some (index j t)) x = a
  generalize r v (some (index j t)) y = b
  generalize r v (some (index j t)) (x+y) = d
  calc
    _ = (twist j t x)^2 * (twist j t y)^2 *
      ((a:ℂ)*b*d) := by ring
    _ = _ := by rw [twist_square,twist_square,one_mul,one_mul]

omit [DecidableEq K] in
theorem finite_moments (t : K) :
    second (r (lift j v) (some t)) = second (r v (some (index j t))) ∧
    third (r (lift j v) (some t)) = third (r v (some (index j t))) ∧
    magic (r (lift j v) (some t)) = magic (r v (some (index j t))) := by
  refine ⟨?_,?_,?_⟩
  · symm
    exact Fintype.sum_of_injective j j.injective _ _
      (fun x hx => by simp [off j v t hx]) (fun i => by rw [on_square])
  · symm
    refine Fintype.sum_of_injective j j.injective _ _
      (fun x hx => by simp [off j v t hx]) (fun i => ?_)
    refine Fintype.sum_of_injective j j.injective _ _
      (fun x hx => by simp [off j v t hx]) (fun a => ?_)
    exact (on_triple j v t i a).symm
  · symm
    exact Fintype.sum_of_injective j j.injective _ _
      (fun x hx => by simp [off j v t hx]) (fun i => by rw [on_square])

theorem deficit : G (lift j v) = ratio E K * G v := by
  let f (a : E) := magic (r v (some a))
  simp only [G,Fintype.sum_option,vertical_magic,(finite_moments j v _).2.2]
  rw [sum_index j f]
  unfold f
  ring

theorem spread_variance :
    D (lift j v) = ratio E K * (D v + (ratio E K-1) * variance (r v none)) := by
  have h (t : K) : variance (r (lift j v) (some t)) =
      variance (r v (some (index j t))) := by
    rw [variance,variance,(finite_moments j v t).1,(finite_moments j v t).2.1]
  simp only [D,Fintype.sum_option,vertical_variance,h]
  rw [sum_index j (fun a => variance (r v (some a)))]
  ring

/-- No purity assumption is needed for this identity. -/
theorem total :
    T (lift j v) = ratio E K * (T v + (ratio E K-1)/2 * variance (r v none)) := by
  have e := correction_eq (lift j v)
  rw [spread_variance,deficit] at e
  linear_combination e/2 - ratio E K / 2 * correction_eq v

/-- A fixed flat-on-support witness works over every extension. -/
theorem flat (h : variance (r v none) = 0) (hT : T v < 0) : T (lift j v) < 0 := by
  rw [total,h,mul_zero,add_zero]
  exact mul_neg_of_pos_of_neg (ratio_pos E K) hT

end Spread.Restriction
