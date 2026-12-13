module

public import Spread.MUB
public import Spread.Transform
public import Mathlib.FieldTheory.Finite.GaloisField

/-! Existence of the character and quadratic refinements in every binary
dimension. We construct a refinement one binary coordinate at a time. -/
@[expose] public section
noncomputable section
namespace Spread.Binary
open Finset

lemma cases_two (u : ZMod 2) : u = 0 ∨ u = 1 := by
  have h : ∀ u : ZMod 2, u=0 ∨ u=1 := by decide +kernel
  exact h u

def alt (u : ZMod 2) : ℝ := if u = 0 then 1 else -1

lemma alt_add (a b : ZMod 2) : alt (a+b) = alt a * alt b := by
  rcases cases_two a with rfl|rfl <;> rcases cases_two b with rfl|rfl <;>
    simp [alt,CharTwo.add_self_eq_zero]

section Refinement
variable {K : Type} [Field K] [CharP K 2]
variable (χ : K → ℝ)

structure Character : Prop where
  zero : χ 0 = 1
  add : ∀ x y, χ (x+y) = χ x * χ y
  nontrivial : ∃ x, χ x = -1

/-- The pullback of the bicharacter along f has a phase refinement. -/
def Liftable (t : K) (f : K → K) : Prop :=
  (∀ x y, f (x+y) = f x + f y) ∧ f 0 = 0 ∧ ∃ z : K → ℂ,
    z 0 = 1 ∧ ∀ x y, z (x+y) = z x * z y * χ (t*f x*f y)

variable {χ} (hχ : Character χ)
include hχ

lemma abs_one (x : K) : χ x * χ x = 1 := by
  rw [←hχ.add,CharTwo.add_self_eq_zero,hχ.zero]

omit [CharP K 2] in
lemma lift_zero (t : K) : Liftable χ t (fun _ => 0) :=
  ⟨fun _ _ => by simp,rfl,fun _ => 1,rfl,fun _ _ => by simp [hχ.zero]⟩

omit [CharP K 2] in
lemma lift_add (t : K) {f g : K → K} (hf : Liftable χ t f) (hg : Liftable χ t g) :
    Liftable χ t (fun x => f x + g x) := by
  obtain ⟨fadd,fz,u,hu,eu⟩ := hf
  obtain ⟨gadd,gz,v,hv,ev⟩ := hg
  refine ⟨fun x y => by simp only [fadd,gadd];ring,by simp [fz,gz],
    fun x => u x * v x * χ (t*f x*g x),by simp [fz,hu,hv,hχ.zero],fun x y => ?_⟩
  simp only [fadd,gadd,eu,ev,mul_add,add_mul,hχ.add,Complex.ofReal_mul]
  rw [show t*g x*f y=t*f y*g x by ring]
  ring

lemma root (x : K) : ∃ z : ℂ, z*z*χ x = 1 := by
  have h : χ x = 1 ∨ χ x = -1 := sq_eq_one_iff.mp (by rw [sq,abs_one hχ])
  rcases h with h|h
  · exact ⟨1,by simp [h]⟩
  exact ⟨Complex.I,by simp [h]⟩

variable [Algebra (ZMod 2) K]

lemma lift_coordinate (t e : K) (f : K →ₗ[ZMod 2] ZMod 2) :
    Liftable χ t (fun x => f x • e) := by
  obtain ⟨w,hw⟩ := root hχ (t*e*e)
  refine ⟨fun x y => by simp only [map_add,add_smul],by simp,
    fun x => if f x = 0 then 1 else w,by simp,fun x y => ?_⟩
  simp only [map_add]
  rcases cases_two (f x) with h|h <;> rcases cases_two (f y) with g|g <;>
    simp [h,g,CharTwo.add_self_eq_zero,hχ.zero,hw]

omit [Algebra (ZMod 2) K] [CharP K 2] in
lemma lift_sum {ι : Type} (s : Finset ι) (t : K) (f : ι → K → K)
    (h : ∀ i, Liftable χ t (f i)) : Liftable χ t (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lift_zero hχ t
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact lift_add hχ t (h i) ih

variable [FiniteDimensional (ZMod 2) K]

lemma refinement (t : K) : ∃ z : K → ℂ,
    z 0 = 1 ∧ ∀ x y, z (x+y) = z x * z y * χ (t*x*y) := by
  let b := Module.finBasis (ZMod 2) K
  have h := lift_sum hχ univ t (fun i x => b.coord i x • b i)
    (fun i => lift_coordinate hχ t (b i) (b.coord i))
  simp only [Module.Basis.coord_apply,Module.Basis.sum_repr] at h
  exact h.2.2

@[instance_reducible] def fromCharacter : System K := by
  choose z hz e using refinement hχ
  exact ⟨CharTwo.add_self_eq_zero,χ,hχ.zero,hχ.add,hχ.nontrivial,z,hz,e⟩

omit hχ in
theorem existence (K : Type) [Field K] [CharP K 2] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] : Nonempty (System K) := by
  let b := Module.finBasis (ZMod 2) K
  let i : Fin (Module.finrank (ZMod 2) K) := ⟨0,Module.finrank_pos⟩
  let f := b.coord i
  have h : Character (fun x => alt (f x)) := by
    refine ⟨by simp [alt],fun x y => by rw [map_add,alt_add],b i,?_⟩
    simp [f,Module.Basis.coord_apply,Module.Basis.repr_self,alt]
  exact ⟨fromCharacter h⟩
end Refinement

abbrev GF (n : ℕ) := GaloisField 2 n
instance (n : ℕ) : Fintype (GF n) := Fintype.ofFinite _
instance (n : ℕ) : DecidableEq (GF n) := Classical.decEq _
instance (n : ℕ) : System (GF n) := Classical.choice (existence _)

theorem dimension {n : ℕ} (hn : n ≠ 0) : dim (GF n) = (2:ℝ)^n := by
  have h : Fintype.card (GF n) = 2^n := by
    rw [←Nat.card_eq_fintype_card,GaloisField.card 2 n hn]
  rw [dim,h];push_cast; rfl

/-- No separate phase data are required at the call site. -/
theorem all_qubits {n : ℕ} (hn : n ≠ 0) {v : Vec (GF n)} (hv : UnitState v) :
    ((2:ℝ)^n)^2*T v = 4 * ∑ b, ∑ k,
      (folded (tile (chart v b) k) - plain (tile (chart v b) k)) := by
  rw [←dimension hn]
  exact product_fibres hv

end Spread.Binary
