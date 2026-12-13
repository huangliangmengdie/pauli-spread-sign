module

public import Spread.BinaryTrace
public import Mathlib.Tactic.DeriveFintype

/-! A projective-line model of the nonsplit torus in characteristic two.
The formula uses any element ν of absolute trace one. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset

class Twist (K : Type) [Field K] [System K] where
  nu : K
  neg : c nu = -1
export Twist (nu)

inductive Tor (K : Type)
  | top
  | pt (x : K)
  deriving DecidableEq, Fintype
open Tor

section Law
variable {K : Type} [Field K] [System K] [Twist K]

def Q (t : K) := t^2+t+nu

@[simp] lemma trace_nu : c (nu:K) = -1 := Twist.neg

lemma Q_char [Canonical K] (t : K) : c (Q t) = -1 := by
  rw [Q,c_add,AS_char,trace_nu,one_mul]

lemma Q_ne [Canonical K] (t : K) : Q t ≠ 0 := by
  intro e
  have h := Q_char t
  rw [e,c_zero] at h;norm_num at h

variable [DecidableEq K]

def frac (a b : K) := if b=0 then (top : Tor K) else pt (a/b)

def prodT : Tor K → Tor K → Tor K
  | top, x => x
  | x, top => x
  | pt t, pt u => frac (t*u+nu) (t+u+1)

def rev : Tor K → Tor K
  | top => top
  | pt t => pt (t+1)

instance torOne {E : Type} : One (Tor E) := ⟨top⟩
instance : Mul (Tor K) := ⟨prodT⟩
instance : Inv (Tor K) := ⟨rev⟩

@[simp] lemma dot (t u : K) : pt t * pt u = frac (t*u+nu) (t+u+1) := rfl
omit [System K] [Twist K] [DecidableEq K] in
@[simp] lemma flipT (t : K) : (pt t)⁻¹ = pt (t+1) := rfl

lemma prod_comm (x y : Tor K) : x*y=y*x := by
  cases x <;> cases y <;> first | rfl | simp only [dot,mul_comm,add_comm]

def triNum (a b d : K) := a*b*d+nu*(a+b+d+1)
def triDen (a b d : K) := a*b+b*d+d*a+a+b+d+1+nu

variable [Canonical K]

lemma tripleT (a b d : K) :
    (pt a * pt b) * pt d = frac (triNum a b d) (triDen a b d) := by
  by_cases e : a+b+1=0
  · have p : b = a+1 := by
      rw [show a+b+1 = b+(a+1) by ring,add_iff] at e;exact e
    rw [dot,frac,ite_eq_left e]
    subst b
    rw [show triNum a (a+1) d=Q a*d by unfold triNum Q;bin_ring,
      show triDen a (a+1) d=Q a by unfold triDen Q;bin_ring,
      frac,ite_eq_right (Q_ne a),mul_div_cancel_left₀ _ (Q_ne a)]
    rfl
  rw [dot,frac,ite_eq_right e,dot]
  have en : (a*b+nu)/(a+b+1)*d+nu = triNum a b d/(a+b+1) := by
    unfold triNum;field_simp;ring
  have ed : (a*b+nu)/(a+b+1)+d+1 = triDen a b d/(a+b+1) := by
    unfold triDen;field_simp;ring
  rw [en,ed]
  simp only [frac,div_eq_zero_iff,e,or_false,div_div_div_cancel_right₀ e]

instance : CommGroup (Tor K) where
  mul_comm := prod_comm
  one_mul := by intro x; cases x <;> rfl
  mul_one := by intro x; cases x <;> rfl
  inv_mul_cancel := by
    rintro (_|x)
    · rfl
    rw [flipT,dot,frac,ite_eq_left (show x+1+x+1=0 by bin_ring)]
    rfl
  mul_assoc := by
    rintro (_|a) (_|b) (_|d)
    all_goals try rfl
    · rw [prod_comm (pt a * pt b) top]
      rfl
    rw [prod_comm (pt a) (pt b*pt d),tripleT,tripleT]
    unfold triNum triDen
    congr 1 <;> ring

@[simp] lemma pt_sq (t : K) : (pt t)^2=pt (t^2+nu) := by
  rw [sq,dot,frac,twice,zero_add,ite_eq_right one_ne_zero,div_one,sq]

omit [Field K] [System K] [Twist K] [DecidableEq K] [Canonical K] in
lemma pt_ne (t : K) : pt t ≠ (1:Tor K) := by
  change pt t ≠ top
  simp

omit [Canonical K] in
lemma pt_mul {t u : K} (h : t+u+1 ≠ 0) :
    pt t * pt u = pt ((t*u+nu)/(t+u+1)) := by
  rw [dot,frac,ite_eq_right h]

lemma pt_inv (u : K) : pt u * pt (u+1) = (1:Tor K) := by
  rw [←flipT,mul_inv_cancel]

lemma pt_eq {u v w : K} : pt u * pt v = pt w ↔
    u*v+w*(u+v)+w+nu=0 := by
  rw [dot,frac]
  by_cases h : u+v+1=0
  · have e : v=u+1 := by
      rw [show u+v+1=v+(u+1) by ring,add_iff] at h;exact h
    rw [ite_eq_left h,e,show u*(u+1)+w*(u+(u+1))+w+nu=Q u by unfold Q;bin_ring]
    simp [Q_ne]
  rw [ite_eq_right h,pt.injEq,div_eq_iff h,←add_iff]
  rw [show u*v+nu+w*(u+v+1)=u*v+w*(u+v)+w+nu by ring]

end Law

section Sums
variable {K : Type} [Fintype K]
def torEquiv : Option K ≃ Tor K where
  toFun := fun a => match a with | none => top | some t => pt t
  invFun := fun a => match a with | top => none | pt t => some t
  left_inv := by rintro (_|t) <;> rfl
  right_inv := by rintro (_|t) <;> rfl

lemma tor_sum {A : Type} [AddCommMonoid A] (f : Tor K → A) :
    ∑ x, f x = f top + ∑ t, f (pt t) := by
  rw [←Equiv.sum_comp torEquiv f,Fintype.sum_option];rfl
lemma tor_card : Fintype.card (Tor K) = Fintype.card K + 1 := by
  rw [←Fintype.card_congr (torEquiv (K:=K)),Fintype.card_option]

end Sums
end Spread.NT
