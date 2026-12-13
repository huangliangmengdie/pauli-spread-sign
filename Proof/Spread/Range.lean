module

public import Spread.Cyclic
public import Mathlib.FieldTheory.Finite.Basic

/-! Reduction of the existence of a large special value to the standard
binary Kloosterman range theorem. The range theorem is an explicit
hypothesis, never an axiom. -/
@[expose] public section
noncomputable section
namespace Spread.NT
open Finset
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [System K] [Canonical K]

/-- The range assertion of Lachaud and Wolfmann, in the convention
excluding the term at zero. Only the displayed direction is needed. -/
def RangeInput (K : Type) [Field K] [Fintype K] [DecidableEq K] [System K] : Prop :=
  ∀ t : ℤ, t % 4 = 3 → (t:ℝ)^2 < 4*dim K → ∃ a : K, a ≠ 0 ∧ kl a = t

lemma mod_card {n : ℕ} (ho : Odd n) : (2:ℕ)^n % 3 = 2 := by
  obtain ⟨j,rfl⟩ := ho
  have h : 2^2 ≡ 1 [MOD 3] := by decide
  have e := (h.pow j).mul_right 2
  rw [one_pow,one_mul,←pow_mul,←pow_succ] at e
  exact e

lemma minus_one (hq : Fintype.card K % 3 = 2) : c (1:K) = -1 := by
  rcases sign (1:K) with h | h
  · obtain ⟨x,hx⟩ := has_root h
    have he : x^3=1 := by
      rw [show x^3 = (x+1)*(x^2+x)+x by bin_ring,hx,mul_one,add_comm x 1,add_twice]
    have e := FiniteField.pow_card x
    rw [show Fintype.card K = 3*(Fintype.card K/3)+2 by omega,
      pow_add,pow_mul,he,one_pow,one_mul] at e
    rw [e,twice] at hx
    exact (zero_ne_one hx).elim
  exact h

lemma parameter {a : K} (ha : a ≠ 0) (hq : Fintype.card K % 3 = 2)
    {t : ℤ} (ht : 3 ∣ t) (h : kl a = t) :
    ∃ k ∈ good K, k^3*(k+1) = a := by
  have hc := minus_one hq
  obtain ⟨u,rfl⟩ := cube_surj hc a
  have hu : u ≠ 0 := by intro e; simp [e] at ha
  have tr : c u = 1 := by
    rcases sign u with e|e
    · exact e
    obtain ⟨z,hz⟩ := mod_three hc hu
    obtain ⟨s,rfl⟩ := ht
    rw [h,e,dim] at hz
    have hh : (3*s)^2 - (Fintype.card K:ℤ) = -1 + 3*z := by
      apply Int.cast_injective (α:=ℝ)
      push_cast at hz ⊢
      exact hz
    rw [show (3*s)^2=9*s^2 by ring] at hh
    omega
  obtain ⟨w,hw⟩ := has_root tr
  obtain ⟨y,hy,hy'⟩ : ∃ y : K, y^2+y=u ∧ c y=1 := by
    rcases sign w with g|g
    · exact ⟨w,hw,g⟩
    exact ⟨w+1,by rw [show (w+1)^2+(w+1)=w^2+w by bin_ring,hw],
      by rw [c_add,g,hc];norm_num⟩
  obtain ⟨v,hv⟩ := has_root hy'
  have em : (v^3+1)^3*((v^3+1)+1)=u^3 := by
    rw [add_twice,←mul_pow,show (v^3+1)*v=(v^2+v)^2+(v^2+v) by bin_ring,hv,hy]
  refine ⟨v^3+1,?_,em⟩
  rw [←em] at ha
  rw [mem_good]
  exact ⟨fun e => ha (by simp [e]),fun e => ha (by simp [e])⟩

/-- One odd multiple of three in the required interval, with sign chosen
to be -1 modulo 4. -/
lemma target_number {n : ℕ} (ho : Odd n) (hn : 5 ≤ n) :
    ∃ t : ℤ, 3 ∣ t ∧ t % 4 = 3 ∧
      5*(2:ℝ)^n ≤ 2*(t:ℝ)^2 ∧ (t:ℝ)^2 < 4*(2:ℝ)^n := by
  obtain ⟨j,rfl⟩ := ho
  have hj : 2 ≤ j := by omega
  let r := (2:ℕ)^j
  have rd : 4 ∣ r := pow_dvd_pow 2 hj
  have r0 : 4 ≤ r := Nat.pow_le_pow_right (by decide : 0<2) hj
  let m := 6*((3*r+3)/8)+3
  have ma : 9*r ≤ 4*m := by unfold m;omega
  have mb : 4*m ≤ 11*r := by
    have t : r=4 ∨ r=8 ∨ 12≤r := by omega
    unfold m
    rcases t with h|h|h
    · rw [h]; decide
    · rw [h]; decide
    omega
  obtain ⟨t,ht,h3,h4⟩ : ∃ t : ℤ, (t=(m:ℤ) ∨ t=-(m:ℤ)) ∧ 3 ∣ t ∧ t%4=3 := by
    by_cases h : (m:ℤ)%4=3
    · exact ⟨m,Or.inl rfl,by unfold m;omega,h⟩
    exact ⟨-(m:ℤ),Or.inr rfl,by unfold m;omega,by unfold m at *;omega⟩
  refine ⟨t,h3,h4,?_⟩
  have a : 9*(r:ℝ) ≤ 4*(m:ℝ) := by exact_mod_cast ma
  have b : 4*(m:ℝ) ≤ 11*(r:ℝ) := by exact_mod_cast mb
  have c : 4 ≤ (r:ℝ) := by exact_mod_cast r0
  have d : (2:ℝ)^(2*j+1) = (r:ℝ)^2*2 := by
    unfold r; push_cast;rw [pow_succ,mul_comm 2 j,pow_mul]
  have e : (t:ℝ)^2=(m:ℝ)^2 := by rcases ht with rfl|rfl <;> push_cast <;> ring
  rw [d,e]
  have h2 : 0 < (r:ℝ)^2 := by positivity
  constructor
  · nlinarith [sq_le_sq₀ (by positivity) (by positivity) |>.mpr a]
  · nlinarith [sq_le_sq₀ (by positivity) (by positivity) |>.mpr b]

theorem large_value {n : ℕ} (ho : Odd n) (hn : 5 ≤ n)
    (he : Fintype.card K = 2^n) (input : RangeInput K) :
    ∃ k ∈ good K, 5*dim K ≤ 2*kl (k^3*(k+1))^2 := by
  have hd : dim K=(2:ℝ)^n := by rw [dim,he];push_cast; rfl
  obtain ⟨t,h3,h4,a,b⟩ := target_number ho hn
  obtain ⟨x,hx,h⟩ := input t h4 (by rw [hd];exact b)
  obtain ⟨k,hk,p⟩ := parameter hx (by rw [he];exact mod_card ho) h3 h
  exact ⟨k,hk,by rw [p,h,hd];exact a⟩

end Spread.NT
