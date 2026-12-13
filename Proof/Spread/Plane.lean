module

public import Spread.Torus

/-! Anisotropic norm on the phase plane and completion of the square. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset

abbrev Plane (K : Type) := K × K

variable {K : Type} [Field K] [System K] [Twist K]

def B (a b : Plane K) := a.1*b.1 + a.1*b.2 + nu*a.2*b.2
def normP (a : Plane K) := a.1^2 + a.1*a.2 + nu*a.2^2

@[simp] lemma B_diag (a : Plane K) : B a a = normP a := by
  unfold B normP;ring
lemma B_right (a b d : Plane K) : B a (b+d) = B a b + B a d := by
  simp only [B,Prod.fst_add,Prod.snd_add];ring
lemma norm_add (a b : Plane K) :
    normP (a+b) = normP a + normP b + (B a b + B b a) := by
  simp only [normP,B,Prod.fst_add,Prod.snd_add]
  ring

def affine (u : K) (b : Plane K) : Plane K :=
  (u*b.1+nu*b.2,b.1+(u+1)*b.2)
def cross (u : K) (a b : Plane K) := u*(B a b + B b a)+B a b

lemma cross_eq (u : K) (a b : Plane K) :
    cross u a b = a.1*(affine u b).2 + a.2*(affine u b).1 := by
  unfold cross B affine;dsimp;bin_ring

lemma norm_affine (u : K) (a : Plane K) : normP (affine u a) = Q u * normP a := by
  unfold normP Q affine;dsimp;bin_ring

variable [Canonical K]

lemma norm_eq (a : Plane K) : normP a=0 ↔ a=0 := by
  by_cases h : a.2=0
  · simp [normP,Prod.ext_iff,h]
  have e : normP a = a.2^2 * Q (a.1/a.2) := by
    unfold normP Q
    field_simp
  simp [e,h,Q_ne,Prod.ext_iff]

lemma affine_eq (u : K) (a : Plane K) : affine u a=0 ↔ a=0 := by
  rw [←norm_eq,norm_affine,mul_eq_zero,or_iff_right (Q_ne _),norm_eq]

variable [Fintype K] [DecidableEq K]

lemma norm_char {s : K} (hs : s ≠ 0) : (∑ a : Plane K, c (s*normP a)) = -dim K := by
  obtain ⟨p,rfl⟩ := sq_bij.surjective s
  have p0 := (pow_ne_zero_iff (by decide : 2 ≠ 0)).mp hs
  have h (x z : K) : c (p^2*normP (x,z)) =
      c (p^2*nu*z^2) * c ((p+p^2*z)*x) := by
    rw [show p^2*normP (x,z) = p^2*nu*z^2+((p*x)^2+p^2*z*x) by
      simp only [normP];ring,c_add,c_add,frob,add_mul,c_add]
  have e (z : K) : p+p^2*z=0 ↔ z=1/p := by
    rw [add_iff,eq_comm,eq_div_iff p0,show p^2*z=p*(z*p) by ring,
      show p*(z*p)=p ↔ z*p=1 from mul_eq_left₀ p0]
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [h,←mul_sum,c_sum,e,mul_ite,mul_zero,Fintype.sum_ite_eq']
  rw [show p^2*nu*(1/p)^2=nu by field_simp,trace_nu,neg_one_mul]

lemma cross_char (u : K) (b : Plane K) :
    ∑ a, c (cross u a b) = if b=0 then (dim K)^2 else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [cross_eq,c_add,←mul_sum,←sum_mul]
  simp_rw [mul_comm _ (affine u b).2,mul_comm _ (affine u b).1,c_sum]
  have e : b=0 ↔ (affine u b).1=0 ∧ (affine u b).2=0 := by rw [←affine_eq u b,Prod.ext_iff];rfl
  simp only [e]
  split_ifs <;> simp_all [sq]

lemma gauss_shift {s : K} (hs : s ≠ 0) (u : K) (b : Plane K) :
    ∑ a, c (s*normP a+cross u a b) =
      -dim K*c (Q u/s*normP b) := by
  let r : Plane K := ((affine u b).1/s,(affine u b).2/s)
  have h (a : Plane K) : s*normP (a+r) = (s*normP a+cross u a b)+Q u/s*normP b := by
    rw [norm_add,cross_eq,div_mul_eq_mul_div,←norm_affine]
    unfold r B normP
    dsimp
    field_simp
    bin_ring
  have e := Equiv.sum_comp (Equiv.addRight r) (fun a => c (s*normP a))
  simp only [Equiv.coe_addRight,h,c_add _ (Q u/s*normP b),←sum_mul,norm_char hs] at e
  rw [←e,mul_assoc,c_mul,mul_one]

end Spread.NT
