module

public import Spread.Gaussian
public import Spread.F16

/-! Exact real and complex computations for the explicit witnesses.
We implement the ring operations on pairs of integers and prove that the
results agree with the definitions on complex vectors. -/
@[expose] public section
noncomputable section
namespace Spread.Sixteen
open Eight.Exact (GI val prod bar unit4 unit4_val val_prod val_bar)
open F16
open Finset hiding val prod
open scoped ComplexConjugate

abbrev Word := F16 → GI
def tab16 {X : Type} (a b c d e f g h i j k l m n o p : X) : F16 → X
  | e0 => a | e1 => b | e2 => c | e3 => d
  | e4 => e | e5 => f | e6 => g | e7 => h
  | e8 => i | e9 => j | e10 => k | e11 => l
  | e12 => m | e13 => n | e14 => o | e15 => p

def signZ (x : F16) : ℤ := if parity x then -1 else 1
lemma signZ_eq (x : F16) : (signZ x : ℝ) = c x := by
  change _ = paritySign (parity x)
  simp [paritySign,signZ,apply_ite Int.cast]
def phaseZ (a : Rows F16) (x : F16) := match a with
  | none => ((1,0) : GI)
  | some t => unit4 (exponent t x)
lemma phaseZ_val (a : Rows F16) (x : F16) : val (phaseZ a x) = phase a x := by
  cases a with
  | none => apply Complex.ext <;> simp [val,phaseZ,phase]
  | some t => exact unit4_val (exponent t x)

def opZ (w : Word) (a : Rows F16) (x i : F16) :=
  prod (prod (phaseZ a x) (signZ (freq a x*i),0)) (w (i + disp a x))

def unpack (w : Word) : (Vec F16) := fun i => val (w i)
lemma opZ_val (w : Word) (a : Rows F16) (x i : F16) :
    val (opZ w a x i) = op a x (unpack w) i := by
  have h (y) : val (signZ y,0) = (c y : ℂ) := by
    apply Complex.ext <;> simp [val,signZ_eq]
  rw [opZ,val_prod,val_prod,phaseZ_val,h]
  rfl

def sum16 (f : F16 → ℤ) := f e0 + f e1 + f e2 + f e3 + f e4 + f e5 + f e6 + f e7 +
  f e8 + f e9 + f e10 + f e11 + f e12 + f e13 + f e14 + f e15

lemma sum16_eq (f : F16 → ℤ) : (sum16 f : ℝ) = ∑ i, (f i : ℝ) := by
  rw [sum_all]; simp [sum16]

def raw (w : Word) (a : Rows F16) (x : F16) : ℤ :=
  sum16 fun i => (prod (bar (w i)) (opZ w a x i)).1

lemma raw_eq (w : Word) (a : Rows F16) (x : F16) : (raw w a x : ℝ) = r (unpack w) a x := by
  rw [raw,sum16_eq,r,pair,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  change (val (prod (bar (w i)) (opZ w a x i))).re = _
  rw [val_prod,val_bar,opZ_val];rfl

def state (w : Word) (n : ℝ) : (Vec F16) := fun i => val (w i) / Real.sqrt n

lemma state_r (w : Word) {n : ℝ} (hn : 0 ≤ n) (a : Rows F16) (x : F16) :
    r (state w n) a x = (raw w a x : ℝ)/n := by
  rw [raw_eq]
  have e : pair (state w n) (op a x (state w n)) =
      pair (unpack w) (op a x (unpack w)) / (n : ℂ) := by
    rw [pair,pair,sum_div]
    refine sum_congr rfl fun i _ => ?_
    simp only [op,state,unpack,map_div₀,Complex.conj_ofReal]
    rw [←mul_div_assoc (phase a x * _),div_mul_div_comm,←sq,←Complex.ofReal_pow,Real.sq_sqrt hn]
  rw [r,e,Complex.div_ofReal_re]
  rfl

lemma state_unit (w : Word) {n : ℝ} (hn : 0 < n)
    (h : (raw w none 0 : ℝ) = n) : UnitState (state w n) := by
  unfold UnitState
  rw [← r_zero _ none,state_r _ hn.le,h,div_self hn.ne']

def input : Word := tab16
  (0,0) (3,4) (0,5) (-5,0) (-3,4) (0,-5) (-5,0) (3,-4)
  (-4,3) (4,3) (0,-5) (-3,-4) (-4,-3) (4,3) (4,-3) (5,0)
def witness := state input 375

def tab : Rows F16 → F16 → ℤ
  | none => tab16 375 (-25) (-25) (-25) (-25) (-25) (-25) (-25) (-25) (-25) (-25) (-25) (-25) (-25) (-25) (-25)
  | some x => tab16
    (tab16 375 (-54) (-12) (-66) (-6) (-40) (-2) (-58) (-12) (-12) (-68) (-10) 0 (-48) 0 18)
    (tab16 375 (-72) 92 148 (-188) 68 (-88) (-82) 48 26 128 (-60) 26 32 (-30) 82)
    (tab16 375 (-86) (-204) 94 54 68 46 (-34) 26 (-94) (-154) 80 70 (-14) (-170) (-56))
    (tab16 375 (-168) 4 68 152 (-40) (-124) 134 (-74) 72 (-26) 150 92 (-74) 60 56)
    (tab16 375 106 (-154) (-108) 46 140 16 (-44) 134 (-54) (-48) 70 (-98) 34 80 62)
    (tab16 375 128 (-66) 74 8 88 194 24 74 (-108) (-52) 40 24 134 90 (-122))
    (tab16 375 34 22 12 106 (-112) 52 (-72) (-88) 168 114 140 (-124) 108 10 64)
    (tab16 375 (-88) 38 114 28 (-60) 42 52 (-68) (-134) (-14) (-70) 2 68 140 (-184))
    (tab16 375 (-154) 56 66 68 (-226) (-4) (-116) 88 (-68) (-68) 130 78 (-86) (-110) 12)
    (tab16 375 108 (-16) (-28) (-134) (-30) 66 184 68 34 128 (-40) 64 146 (-20) 132)
    (tab16 375 134 (-32) (-94) 88 (-70) 152 72 (-34) (-46) (-54) (-180) 36 (-48) (-80) (-194))
    (tab16 375 12 112 52 (-74) 126 (-142) 52 26 8 (-126) (-30) 178 128 70 66)
    (tab16 375 46 162 (-92) (-88) (-66) 62 42 34 (-206) 112 (-70) 160 108 50 (-52))
    (tab16 375 28 (-102) 86 94 (-70) 132 182 (-186) 28 108 20 (-46) 92 (-60) (-52))
    (tab16 375 (-26) 26 188 (-68) (-30) 54 (-54) 132 (-88) (-106) 120 110 66 160 46)
    (tab16 375 52 74 46 (-86) (-34) (-24) 86 (-168) 74 (-34) 70 132 154 130 (-54))
    x

set_option maxHeartbeats 24000000 in
lemma raw_table : ∀ b x, raw input b x = tab b x := by decide +kernel

theorem unit : UnitState witness := by
  refine state_unit input (by norm_num) ?_
  rw [raw_table,show tab none 0 = 375 from rfl]
  norm_num

lemma values (b x) : r witness b x = (tab b x:ℝ) / 375 := by
  rw [witness,state_r _ (by norm_num),raw_table]

def vz (f : F16 → ℤ) : ℤ :=
  375 * sum16 (fun x => sum16 fun y => f x * f y * f (x+y)) -
    (sum16 fun x => f x ^ 2)^2

def cz (f : F16 → ℤ) : ℤ :=
  vz f - sum16 (fun x => (f x)^2 * (375^2 - (f x)^2))

lemma variance_eq (b) : variance (r witness b) = (vz (tab b):ℝ)/375^4 := by
  simp only [variance,second,third,values,vz,Int.cast_sub,Int.cast_mul,
    Int.cast_ofNat,sum16_eq,Int.cast_pow,div_mul_div_comm,div_pow,← sum_div]
  ring

lemma correction_eq (b) :
    correction (r witness b) = (cz (tab b):ℝ)/(2*375^4) := by
  have h (n : ℤ) :
      ((n:ℝ)/375)^2*(1-((n:ℝ)/375)^2) =
      ((↑(n^2 * (375^2 - n^2) : ℤ)):ℝ) / 375^4 := by push_cast; ring
  simp only [correction,variance_eq,magic,values,h,←sum_div,cz,Int.cast_sub,sum16_eq]
  ring

theorem vertical_variance : variance (r witness none) = 0 := by
  rw [variance_eq,show vz (tab none) = 0 by decide +kernel]
  norm_num

set_option maxHeartbeats 16000000 in
lemma check : cz (tab none) + sum16 (fun t => cz (tab (some t))) = -7243079904 := by
  decide +kernel

theorem total : T witness = -402393328/2197265625 := by
  simp only [T,correction_eq,←sum_div,Fintype.sum_option,←sum16_eq,← Int.cast_add,check]
  norm_num

end Spread.Sixteen
