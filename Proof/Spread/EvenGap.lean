module

public import Spread.OddGap

/-! Rational arithmetic for the even-degree test. Positivity at the
two endpoints is certified by expansion in nonnegative powers of q−1024.
The endpoint in x is chosen to keep the later Jacobi bound simple. -/
@[expose] public section
noncomputable section
namespace Spread.NT

def capS (a x : ℝ) := x^2/2+(a-x)^2/6
def boundEven (q x : ℝ) :=
  allowance q (q-1) (meanS q 1) (capS (meanS q 1) x) +
  allowance q (q+1) (meanU q) (meanU q^2/4)
def endpoint (q : ℝ) := 6/7+8/q

lemma cap_endpoint {x r : ℝ} (a : ℝ) (hx : 0 ≤ x) (hr : x ≤ r) :
    capS a x ≤ capS a 0 ∨ capS a x ≤ capS a r := by
  unfold capS
  rcases le_total (2*x) a with e|e
  · left; nlinarith [mul_nonneg hx (sub_nonneg.mpr e)]
  right
  have h : 0 ≤ 2*(x+r)-a := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) h]

set_option maxHeartbeats 3000000 in
lemma gap_zero {q : ℝ} (hq : 1024 ≤ q) :
    boundEven q 0 < target q 1 := by
  have hq0 : 0 < q := by linarith
  have hn : 0 < q-1 := by linarith
  have hm : 0 < q+1 := by linarith
  have ht : 0 ≤ q-1024 := by linarith
  have eq : target q 1 - boundEven q 0 =
      (3*(q-1024)^7+21735*(q-1024)^6+67477609*(q-1024)^5+
       116366263833*(q-1024)^4+120389053286752*(q-1024)^3+74720668260788772*(q-1024)^2+
       25761187005400688288*(q-1024)+3805917198407859601280)/(24*(q-1)^3*(q+1)) := by
    unfold target energyB offsetS offsetU boundEven capS allowance meanS meanU
    field_simp
    ring
  rw [←sub_pos,eq]
  positivity

set_option maxHeartbeats 4800000 in
lemma gap_right {q : ℝ} (hq : 1024 ≤ q) :
    boundEven q (endpoint q) < target q 1 := by
  have hq0 : 0 < q := by linarith
  have hn : 0 < q-1 := by linarith
  have hm : 0 < q+1 := by linarith
  have ht : 0 ≤ q-1024 := by linarith
  have eq : target q 1 - boundEven q (endpoint q) =
      (3*(q-1024)^11+31671*(q-1024)^10+151171369*(q-1024)^9+
       430273048233*(q-1024)^8+810529475544496*(q-1024)^7+1059545705103941412*(q-1024)^6+
       978945442618141039888*(q-1024)^5+637642398090566934145888*(q-1024)^4+
       285913329247538978536320192*(q-1024)^3+83602368731893775303706441344*(q-1024)^2+
       14227095668909472967404661138432*(q-1024)+1052191919683369560694224896030720)/
      (1176*q^4*(q-1)^3*(q+1)) := by
    unfold target energyB offsetS offsetU boundEven capS allowance meanS meanU endpoint
    field_simp
    ring
  rw [←sub_pos,eq]
  positivity

theorem cubic_mass_forced {q x : ℝ} (hq : 1024 ≤ q) (hx : 0 ≤ x)
    (hr : target q 1 ≤ boundEven q x) : endpoint q < x := by
  by_contra! h
  have hn : 0 ≤ q-1 := by linarith
  rcases cap_endpoint (meanS q 1) hx h with a|a
  · exact (gap_zero hq).not_ge (hr.trans
      (add_le_add (allowance_mono hn a) le_rfl))
  exact (gap_right hq).not_ge (hr.trans
    (add_le_add (allowance_mono hn a) le_rfl))

def artificial (q : ℝ) := (4*q^2-15*q+1)/(q-1)
def raised (q : ℝ) := q-offsetS q 1
def gain (q : ℝ) := 2*(q-1)^2/q
def cubeMass (q x : ℝ) := (q-1)/3*(raised q+gain q*x)-artificial q

lemma artificial_eq {q : ℝ} (hq : 1024 ≤ q) :
    raised q + gain q * meanS q 1 = artificial q := by
  have h : 0 < q := by linarith
  have hn : 0 < q-1 := by linarith
  unfold raised gain offsetS meanS artificial;field_simp;ring

lemma raised_pos {q : ℝ} (hq : 1024 ≤ q) : 0 ≤ raised q := by
  have hn : 0 < q-1 := by linarith
  unfold raised offsetS
  have h : 0 ≤ 2*q^2-13*q+1-2*1*(q-1) := by nlinarith
  rw [neg_div,sub_neg_eq_add]
  have p : 0 ≤ q := by linarith
  positivity

lemma artificial_limit {q : ℝ} (hq : 1024 ≤ q) :
    2 * Real.sqrt q * artificial q ≤ q^2/4 := by
  have h : 0 < q := by linarith
  have hn : 0 < q-1 := by linarith
  have t : artificial q ≤ 4*q := by rw [artificial,div_le_iff₀ hn];nlinarith
  have s : Real.sqrt q ≤ q/32 := by
    rw [Real.sqrt_le_iff]
    constructor <;> nlinarith
  calc
    _ ≤ 2*(q/32)*(4*q) := by
      trans 2*Real.sqrt q * (4*q)
      · exact mul_le_mul_of_nonneg_left t (by positivity)
      gcongr
    _ = _ := by ring

set_option maxHeartbeats 1100000 in
theorem cubeMass_lower {q x : ℝ} (hq : 1024 ≤ q) (hx : endpoint q < x) :
    47*q^2/52 < cubeMass q x := by
  have h : 0 < q := by linarith
  have hn : 0 < q-1 := by linarith
  have ht : 0 ≤ q-1024 := by linarith
  have eq : cubeMass q (endpoint q)-47*q^2/52 =
      ((q-1024)^5+5067*(q-1024)^4+10260404*(q-1024)^3+
       10378604224*(q-1024)^2+5243982423920*(q-1024)+1058782094153408)/
      (1092*q^2*(q-1)) := by
    unfold cubeMass raised offsetS gain artificial endpoint
    field_simp
    ring
  apply lt_trans _ (show cubeMass q (endpoint q) < cubeMass q x by
    unfold cubeMass gain;gcongr)
  rw [←sub_pos,eq]
  positivity

end Spread.NT
