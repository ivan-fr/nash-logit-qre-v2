import LogitQRE2.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# Pure-Kernel Fixed-Point Rational Interval Arithmetic & Certified `exp`/`softmax`

Author: Ivan Bešević (Independent Researcher, ORCID: 0009-0004-4124-1465)

Fast, pure-kernel fixed-point dyadic interval arithmetic `QIv` at scale `qScale = 2^64`:
1. Sound outward-rounded arithmetic (`add`, `sub`, `neg`, `scaleInt`, `mul`, `divNat`,
   `divPosNonneg`, `ofInt`, `ofRat`, `point`, `absMax`).
2. Tail-recursive `Fin` aggregations (`sumFinInt`, `sumFinQIv`, `maxFinHi`) proved equal
   to Mathlib's `Finset.sum` for fast kernel reduction.
3. Proven-sound `QIv.expNeg k I` enclosing `Real.exp (-x)` on `x ∈ I` (`I.lo ≥ 0`)
   via `2^k` argument halving and 5-term alternating Taylor bounds.
4. Proven-sound two-sided `QIv.expAnyWithOk k I` enclosing `Real.exp x` on arbitrary
   signed intervals `I` (supporting positive-feedback unnormalized exponential systems).
5. Shift-invariant `softmaxQIv` proved sound against `LogitQRE2.softmax`.
-/

namespace LogitQRE2

/-! ### 1. Fixed-Point Scale and Outward Integer Division -/

/-- Dyadic fixed-point scale `2^64`. -/
def qScale : ℤ := 18446744073709551616

lemma qScale_pos : (0 : ℤ) < qScale := by decide

lemma qScale_pos_real : (0 : ℝ) < (qScale : ℝ) := by
  unfold qScale; positivity

/-- Downward integer division `⌊a / b⌋` (for `b > 0`). -/
def rdownDiv (a b : ℤ) : ℤ := Int.ediv a b

/-- Upward integer division `⌈a / b⌉` (for `b > 0`). -/
def rupDiv (a b : ℤ) : ℤ := -Int.ediv (-a) b

lemma rdownDiv_le {a b : ℤ} (hb : 0 < b) :
    (rdownDiv a b : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  unfold rdownDiv
  have hb_ne : b ≠ 0 := ne_of_gt hb
  have hmul : Int.ediv a b * b ≤ a := Int.ediv_mul_le a hb_ne
  have hmulR : (Int.ediv a b : ℝ) * (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hmul
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  exact (le_div_iff₀ hbR).mpr hmulR

lemma le_rupDiv {a b : ℤ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (rupDiv a b : ℝ) := by
  unfold rupDiv
  have h := rdownDiv_le (a := -a) hb
  unfold rdownDiv at h
  push_cast at h ⊢
  rw [neg_div] at h
  linarith

lemma rdownDiv_nonneg {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ rdownDiv a b :=
  Int.ediv_nonneg ha hb

/-! ### 2. Fixed-Point Dyadic Intervals `QIv` -/

/-- Closed fixed-point dyadic interval `[lo / 2^64, hi / 2^64]`. -/
structure QIv where
  lo : ℤ
  hi : ℤ
deriving DecidableEq, Repr

/-- Real membership `x ∈ [I.lo / 2^64, I.hi / 2^64]`. -/
def QIv.mem (I : QIv) (x : ℝ) : Prop :=
  (I.lo : ℝ) / (qScale : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ) / (qScale : ℝ)

def QIv.zero : QIv := ⟨0, 0⟩
def QIv.one : QIv := ⟨qScale, qScale⟩
def QIv.point (c : ℤ) : QIv := ⟨c, c⟩
def QIv.ofInt (n : ℤ) : QIv := ⟨n * qScale, n * qScale⟩
def QIv.ofRat (num : ℤ) (den : ℕ) : QIv :=
  ⟨rdownDiv (num * qScale) (den : ℤ), rupDiv (num * qScale) (den : ℤ)⟩

def QIv.neg (I : QIv) : QIv := ⟨-I.hi, -I.lo⟩
def QIv.add (I J : QIv) : QIv := ⟨I.lo + J.lo, I.hi + J.hi⟩
def QIv.sub (I J : QIv) : QIv := ⟨I.lo - J.hi, I.hi - J.lo⟩

def QIv.scaleInt (c : ℤ) (I : QIv) : QIv :=
  if 0 ≤ c then ⟨c * I.lo, c * I.hi⟩ else ⟨c * I.hi, c * I.lo⟩

def QIv.mul (I J : QIv) : QIv :=
  let p1 := I.lo * J.lo
  let p2 := I.lo * J.hi
  let p3 := I.hi * J.lo
  let p4 := I.hi * J.hi
  let mn := min (min p1 p2) (min p3 p4)
  let mx := max (max p1 p2) (max p3 p4)
  ⟨rdownDiv mn qScale, rupDiv mx qScale⟩

def QIv.divNat (I : QIv) (c : ℕ) : QIv :=
  ⟨rdownDiv I.lo (c : ℤ), rupDiv I.hi (c : ℤ)⟩

def QIv.divPosNonneg (I J : QIv) : QIv :=
  ⟨rdownDiv (I.lo * qScale) J.hi, rupDiv (I.hi * qScale) J.lo⟩

def QIv.absMax (I : QIv) : ℤ :=
  max (Int.natAbs I.lo : ℤ) (Int.natAbs I.hi : ℤ)

lemma QIv.mem_zero : QIv.zero.mem 0 := by
  simp [QIv.mem, QIv.zero]

lemma QIv.mem_one : QIv.one.mem 1 := by
  have hS : (qScale : ℝ) ≠ 0 := ne_of_gt qScale_pos_real
  simp [QIv.mem, QIv.one, div_self hS]

lemma QIv.mem_point (c : ℤ) : (QIv.point c).mem ((c : ℝ) / (qScale : ℝ)) :=
  ⟨le_rfl, le_rfl⟩

lemma QIv.mem_ofInt (n : ℤ) : (QIv.ofInt n).mem (n : ℝ) := by
  have hS : (qScale : ℝ) ≠ 0 := ne_of_gt qScale_pos_real
  simp [QIv.mem, QIv.ofInt, mul_div_cancel_right₀ _ hS]

lemma QIv.mem_ofRat (num : ℤ) {den : ℕ} (hden : 0 < den) :
    (QIv.ofRat num den).mem ((num : ℝ) / (den : ℝ)) := by
  have hS : (0 : ℝ) < (qScale : ℝ) := qScale_pos_real
  have hdenZ : (0 : ℤ) < (den : ℤ) := Int.natCast_pos.mpr hden
  unfold QIv.mem QIv.ofRat
  constructor
  · have h1 := rdownDiv_le (a := num * qScale) hdenZ
    rw [div_le_iff₀ hS]
    calc (rdownDiv (num * qScale) (den : ℤ) : ℝ)
        ≤ ((num * qScale : ℤ) : ℝ) / ((den : ℤ) : ℝ) := h1
      _ = (num : ℝ) / (den : ℝ) * (qScale : ℝ) := by push_cast; ring
  · have h2 := le_rupDiv (a := num * qScale) hdenZ
    rw [le_div_iff₀ hS]
    calc (num : ℝ) / (den : ℝ) * (qScale : ℝ)
        = ((num * qScale : ℤ) : ℝ) / ((den : ℤ) : ℝ) := by push_cast; ring
      _ ≤ (rupDiv (num * qScale) (den : ℤ) : ℝ) := h2

lemma QIv.mem_neg {I : QIv} {x : ℝ} (h : I.mem x) : (QIv.neg I).mem (-x) := by
  unfold QIv.mem QIv.neg at *
  push_cast
  rw [neg_div, neg_div]
  exact ⟨neg_le_neg h.2, neg_le_neg h.1⟩

lemma QIv.mem_add {I J : QIv} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (QIv.add I J).mem (x + y) := by
  unfold QIv.mem QIv.add at *
  push_cast
  rw [add_div, add_div]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

lemma QIv.mem_sub {I J : QIv} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (QIv.sub I J).mem (x - y) := by
  unfold QIv.mem QIv.sub at *
  push_cast
  rw [sub_div, sub_div]
  exact ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

lemma QIv.mem_scaleInt (c : ℤ) {I : QIv} {x : ℝ} (hx : I.mem x) :
    (QIv.scaleInt c I).mem ((c : ℝ) * x) := by
  unfold QIv.mem QIv.scaleInt at *
  split_ifs with hc
  · have hcR : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    push_cast
    rw [mul_div_assoc, mul_div_assoc]
    exact ⟨mul_le_mul_of_nonneg_left hx.1 hcR, mul_le_mul_of_nonneg_left hx.2 hcR⟩
  · have hcR : (c : ℝ) ≤ 0 := by
      have : c ≤ 0 := by omega
      exact_mod_cast this
    push_cast
    rw [mul_div_assoc, mul_div_assoc]
    exact ⟨mul_le_mul_of_nonpos_left hx.2 hcR, mul_le_mul_of_nonpos_left hx.1 hcR⟩

lemma QIv.mem_mul {I J : QIv} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (QIv.mul I J).mem (x * y) := by
  have hS : (0 : ℝ) < (qScale : ℝ) := qScale_pos_real
  set a : ℝ := (I.lo : ℝ)
  set b : ℝ := (I.hi : ℝ)
  set c : ℝ := (J.lo : ℝ)
  set d : ℝ := (J.hi : ℝ)
  set X : ℝ := x * (qScale : ℝ)
  set Y : ℝ := y * (qScale : ℝ)
  have hX1 : a ≤ X := (div_le_iff₀ hS).mp hx.1
  have hX2 : X ≤ b := (le_div_iff₀ hS).mp hx.2
  have hY1 : c ≤ Y := (div_le_iff₀ hS).mp hy.1
  have hY2 : Y ≤ d := (le_div_iff₀ hS).mp hy.2
  have hmin : min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ X * Y := by
    by_cases hY0 : 0 ≤ Y
    · by_cases ha0 : 0 ≤ a
      · exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (by nlinarith))
      · exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (by nlinarith))
    · by_cases hb0 : 0 ≤ b
      · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by nlinarith))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by nlinarith))
  have hmax : X * Y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
    by_cases hY0 : 0 ≤ Y
    · by_cases hb0 : 0 ≤ b
      · exact le_trans (by nlinarith) (le_trans (le_max_right _ _) (le_max_right _ _))
      · exact le_trans (by nlinarith) (le_trans (le_max_left _ _) (le_max_right _ _))
    · by_cases ha0 : 0 ≤ a
      · exact le_trans (by nlinarith) (le_trans (le_max_right _ _) (le_max_left _ _))
      · exact le_trans (by nlinarith) (le_trans (le_max_left _ _) (le_max_left _ _))
  unfold QIv.mem QIv.mul
  dsimp only
  constructor
  · have hr := rdownDiv_le
      (a := min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi))) qScale_pos
    have hcast : ((min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)) : ℤ) : ℝ)
        = min (min (a * c) (a * d)) (min (b * c) (b * d)) := by
      simp only [Int.cast_min, Int.cast_mul, a, b, c, d]
    rw [hcast] at hr
    rw [div_le_iff₀ hS]
    calc (rdownDiv (min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi))) qScale : ℝ)
        ≤ min (min (a * c) (a * d)) (min (b * c) (b * d)) / (qScale : ℝ) := hr
      _ ≤ (X * Y) / (qScale : ℝ) := div_le_div_of_nonneg_right hmin hS.le
      _ = x * y * (qScale : ℝ) := by
          dsimp only [X, Y]; field_simp [ne_of_gt hS]
  · have hr := le_rupDiv
      (a := max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi))) qScale_pos
    have hcast : ((max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi)) : ℤ) : ℝ)
        = max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
      simp only [Int.cast_max, Int.cast_mul, a, b, c, d]
    rw [hcast] at hr
    rw [le_div_iff₀ hS]
    calc x * y * (qScale : ℝ)
        = (X * Y) / (qScale : ℝ) := by
          dsimp only [X, Y]; field_simp [ne_of_gt hS]
      _ ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) / (qScale : ℝ) :=
          div_le_div_of_nonneg_right hmax hS.le
      _ ≤ (rupDiv (max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi))) qScale : ℝ) := hr

lemma QIv.mem_divNat {I : QIv} {x : ℝ} (hx : I.mem x) {c : ℕ} (hc : 0 < c) :
    (QIv.divNat I c).mem (x / (c : ℝ)) := by
  have hS : (0 : ℝ) < (qScale : ℝ) := qScale_pos_real
  have hcZ : (0 : ℤ) < (c : ℤ) := Int.natCast_pos.mpr hc
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  unfold QIv.mem QIv.divNat
  constructor
  · have h1 := rdownDiv_le (a := I.lo) hcZ
    calc (rdownDiv I.lo (c : ℤ) : ℝ) / (qScale : ℝ)
        ≤ ((I.lo : ℝ) / (c : ℝ)) / (qScale : ℝ) :=
          div_le_div_of_nonneg_right (by simpa using h1) hS.le
      _ = ((I.lo : ℝ) / (qScale : ℝ)) / (c : ℝ) := by ring
      _ ≤ x / (c : ℝ) := div_le_div_of_nonneg_right hx.1 hcR.le
  · have h2 := le_rupDiv (a := I.hi) hcZ
    calc x / (c : ℝ)
        ≤ ((I.hi : ℝ) / (qScale : ℝ)) / (c : ℝ) := div_le_div_of_nonneg_right hx.2 hcR.le
      _ = ((I.hi : ℝ) / (c : ℝ)) / (qScale : ℝ) := by ring
      _ ≤ (rupDiv I.hi (c : ℤ) : ℝ) / (qScale : ℝ) :=
          div_le_div_of_nonneg_right (by simpa using h2) hS.le

lemma QIv.mem_divPosNonneg {I J : QIv} {x y : ℝ}
    (hx : I.mem x) (hy : J.mem y) (hI0 : 0 ≤ I.lo) (hJ0 : 0 < J.lo) :
    (QIv.divPosNonneg I J).mem (x / y) := by
  have hS : (0 : ℝ) < (qScale : ℝ) := qScale_pos_real
  have hI0R : (0 : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast hI0
  have hJ0R : (0 : ℝ) < (J.lo : ℝ) := by exact_mod_cast hJ0
  have hy_pos : 0 < y := lt_of_lt_of_le (div_pos hJ0R hS) hy.1
  have hJhiR : (0 : ℝ) < (J.hi : ℝ) := by
    have : (J.lo : ℝ) / (qScale : ℝ) ≤ (J.hi : ℝ) / (qScale : ℝ) := le_trans hy.1 hy.2
    have hle : (J.lo : ℝ) ≤ (J.hi : ℝ) := (div_le_div_iff_of_pos_right hS).mp this
    linarith
  have hJhiZ : (0 : ℤ) < J.hi := by exact_mod_cast hJhiR
  have hx_nn : 0 ≤ x := le_trans (div_nonneg hI0R hS.le) hx.1
  unfold QIv.mem QIv.divPosNonneg
  constructor
  · have hr := rdownDiv_le (a := I.lo * qScale) hJhiZ
    rw [div_le_iff₀ hS]
    calc (rdownDiv (I.lo * qScale) J.hi : ℝ)
        ≤ ((I.lo * qScale : ℤ) : ℝ) / (J.hi : ℝ) := hr
      _ = ((I.lo : ℝ) / (qScale : ℝ)) / ((J.hi : ℝ) / (qScale : ℝ)) * (qScale : ℝ) := by
          push_cast; field_simp [ne_of_gt hS, ne_of_gt hJhiR]
      _ ≤ (x / y) * (qScale : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hS.le
          exact div_le_div₀ hx_nn hx.1 hy_pos hy.2
  · have hr := le_rupDiv (a := I.hi * qScale) hJ0
    rw [le_div_iff₀ hS]
    have hIhi_nn : (0 : ℝ) ≤ (I.hi : ℝ) / (qScale : ℝ) := le_trans hx_nn hx.2
    calc (x / y) * (qScale : ℝ)
        ≤ (((I.hi : ℝ) / (qScale : ℝ)) / ((J.lo : ℝ) / (qScale : ℝ))) * (qScale : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hS.le
          exact div_le_div₀ hIhi_nn hx.2 (div_pos hJ0R hS) hy.1
      _ = ((I.hi * qScale : ℤ) : ℝ) / (J.lo : ℝ) := by
          push_cast; field_simp [ne_of_gt hS, ne_of_gt hJ0R]
      _ ≤ (rupDiv (I.hi * qScale) J.lo : ℝ) := hr

lemma QIv.abs_le_absMax {I : QIv} {x : ℝ} (h : I.mem x) :
    |x| ≤ (I.absMax : ℝ) / (qScale : ℝ) := by
  have hS : (0 : ℝ) < (qScale : ℝ) := qScale_pos_real
  rw [abs_le]
  have hlo : -I.absMax ≤ I.lo := by
    unfold QIv.absMax
    have h1 : -(Int.natAbs I.lo : ℤ) ≤ I.lo := by omega
    have h2 : (Int.natAbs I.lo : ℤ) ≤ max (Int.natAbs I.lo : ℤ) (Int.natAbs I.hi : ℤ) :=
      le_max_left _ _
    omega
  have hhi : I.hi ≤ I.absMax := by
    unfold QIv.absMax
    have h1 : I.hi ≤ (Int.natAbs I.hi : ℤ) := Int.le_natAbs
    have h2 : (Int.natAbs I.hi : ℤ) ≤ max (Int.natAbs I.lo : ℤ) (Int.natAbs I.hi : ℤ) :=
      le_max_right _ _
    omega
  have hloR : -((I.absMax : ℝ) / (qScale : ℝ)) ≤ (I.lo : ℝ) / (qScale : ℝ) := by
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hlo) hS.le
  have hhiR : (I.hi : ℝ) / (qScale : ℝ) ≤ (I.absMax : ℝ) / (qScale : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hhi) hS.le
  exact ⟨le_trans hloR h.1, le_trans h.2 hhiR⟩

/-! ### 3. Fast Tail-Recursive `Fin` Aggregations -/

/-- Tail-recursive sum of `f : Fin n → ℤ`. -/
def sumFinIntAux {n : ℕ} (f : Fin n → ℤ) : (i : ℕ) → i ≤ n → ℤ → ℤ
  | 0, _, acc => acc
  | i + 1, hi, acc => sumFinIntAux f i (Nat.le_of_succ_le hi) (acc + f ⟨i, hi⟩)

def sumFinInt {n : ℕ} (f : Fin n → ℤ) : ℤ := sumFinIntAux f n le_rfl 0

private lemma sumFinIntAux_eq {n : ℕ} (f : Fin n → ℤ) :
    ∀ (i : ℕ) (hi : i ≤ n) (acc : ℤ),
      sumFinIntAux f i hi acc =
        acc + ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i), f j
  | 0, hi, acc => by simp [sumFinIntAux]
  | i + 1, hi, acc => by
    unfold sumFinIntAux
    rw [sumFinIntAux_eq f i (Nat.le_of_succ_le hi) (acc + f ⟨i, hi⟩)]
    have hset : Finset.univ.filter (fun j : Fin n => j.val < i + 1) =
        insert ⟨i, hi⟩ (Finset.univ.filter (fun j : Fin n => j.val < i)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨i, hi⟩ : Fin n) ∉ Finset.univ.filter (fun j : Fin n => j.val < i) := by simp
    rw [hset, Finset.sum_insert hnot]
    ring

lemma sumFinInt_eq_sum {n : ℕ} (f : Fin n → ℤ) :
    sumFinInt f = ∑ j : Fin n, f j := by
  unfold sumFinInt
  rw [sumFinIntAux_eq]
  have hfilt : Finset.univ.filter (fun j : Fin n => j.val < n) = Finset.univ := by
    ext j; simp
  rw [hfilt, zero_add]

/-- Tail-recursive sum of `f : Fin n → QIv`. -/
def sumFinQIvAux {n : ℕ} (f : Fin n → QIv) : (i : ℕ) → i ≤ n → QIv → QIv
  | 0, _, acc => acc
  | i + 1, hi, acc => sumFinQIvAux f i (Nat.le_of_succ_le hi) (QIv.add acc (f ⟨i, hi⟩))

def sumFinQIv {n : ℕ} (f : Fin n → QIv) : QIv := sumFinQIvAux f n le_rfl QIv.zero

private lemma sumFinQIvAux_lo_hi {n : ℕ} (f : Fin n → QIv) :
    ∀ (i : ℕ) (hi : i ≤ n) (acc : QIv),
      (sumFinQIvAux f i hi acc).lo =
        acc.lo + ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i), (f j).lo ∧
      (sumFinQIvAux f i hi acc).hi =
        acc.hi + ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i), (f j).hi
  | 0, hi, acc => by simp [sumFinQIvAux]
  | i + 1, hi, acc => by
    unfold sumFinQIvAux
    have ih := sumFinQIvAux_lo_hi f i (Nat.le_of_succ_le hi) (QIv.add acc (f ⟨i, hi⟩))
    have hset : Finset.univ.filter (fun j : Fin n => j.val < i + 1) =
        insert ⟨i, hi⟩ (Finset.univ.filter (fun j : Fin n => j.val < i)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨i, hi⟩ : Fin n) ∉ Finset.univ.filter (fun j : Fin n => j.val < i) := by simp
    rw [hset, Finset.sum_insert hnot, Finset.sum_insert hnot]
    simp only [QIv.add] at ih ⊢
    constructor <;> linarith [ih.1, ih.2]

lemma sumFinQIv_lo {n : ℕ} (f : Fin n → QIv) :
    (sumFinQIv f).lo = ∑ j : Fin n, (f j).lo := by
  unfold sumFinQIv
  have h := (sumFinQIvAux_lo_hi f n le_rfl QIv.zero).1
  have hfilt : Finset.univ.filter (fun j : Fin n => j.val < n) = Finset.univ := by ext j; simp
  simpa [QIv.zero, hfilt] using h

lemma sumFinQIv_hi {n : ℕ} (f : Fin n → QIv) :
    (sumFinQIv f).hi = ∑ j : Fin n, (f j).hi := by
  unfold sumFinQIv
  have h := (sumFinQIvAux_lo_hi f n le_rfl QIv.zero).2
  have hfilt : Finset.univ.filter (fun j : Fin n => j.val < n) = Finset.univ := by ext j; simp
  simpa [QIv.zero, hfilt] using h

lemma mem_sumFinQIv {n : ℕ} {F : Fin n → QIv} {x : Fin n → ℝ}
    (hx : ∀ j : Fin n, (F j).mem (x j)) :
    (sumFinQIv F).mem (∑ j : Fin n, x j) := by
  unfold QIv.mem
  rw [sumFinQIv_lo, sumFinQIv_hi]
  push_cast
  rw [Finset.sum_div, Finset.sum_div]
  exact ⟨Finset.sum_le_sum (fun j _ => (hx j).1), Finset.sum_le_sum (fun j _ => (hx j).2)⟩

/-- Maximum upper endpoint of `V : Fin n → QIv` (`n ≥ 1`). -/
def maxFinHiAux {n : ℕ} (V : Fin n → QIv) : (i : ℕ) → i ≤ n → ℤ → ℤ
  | 0, _, acc => acc
  | i + 1, hi, acc => maxFinHiAux V i (Nat.le_of_succ_le hi) (max acc (V ⟨i, hi⟩).hi)

def maxFinHi {n : ℕ} [NeZero n] (V : Fin n → QIv) : ℤ :=
  maxFinHiAux V n le_rfl (V ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩).hi

private lemma le_maxFinHiAux {n : ℕ} (V : Fin n → QIv) :
    ∀ (i : ℕ) (hi : i ≤ n) (acc : ℤ),
      acc ≤ maxFinHiAux V i hi acc ∧
      ∀ j : Fin n, j.val < i → (V j).hi ≤ maxFinHiAux V i hi acc
  | 0, _, acc => ⟨le_rfl, fun j hj => by omega⟩
  | i + 1, hi, acc => by
    unfold maxFinHiAux
    have ih := le_maxFinHiAux V i (Nat.le_of_succ_le hi) (max acc (V ⟨i, hi⟩).hi)
    refine ⟨le_trans (le_max_left _ _) ih.1, fun j hj => ?_⟩
    by_cases hji : j.val < i
    · exact ih.2 j hji
    · have hjeq : j = ⟨i, hi⟩ := Fin.ext (by dsimp; omega)
      subst hjeq
      exact le_trans (le_max_right _ _) ih.1

lemma hi_le_maxFinHi {n : ℕ} [NeZero n] (V : Fin n → QIv) (j : Fin n) :
    (V j).hi ≤ maxFinHi V :=
  (le_maxFinHiAux V n le_rfl _).2 j j.isLt

/-! ### 4. Proven-Sound Enclosures for `Real.exp (-x)` and General `Real.exp x` -/

private lemma exp_neg_taylor_bounds {y : ℝ} (hy : 0 ≤ y) :
    1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 - y ^ 5 / 120 ≤ Real.exp (-y) ∧
    Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 1 - t ≤ Real.exp (-t) := by
    intro t _; linarith [Real.add_one_le_exp (-t)]
  have hd_exp : ∀ s : ℝ, HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-s)) s := by
    intro s
    have h := (hasDerivAt_neg s).exp
    convert h using 1; ring
  have h2 : ∀ t : ℝ, 0 ≤ t → Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
    intro t ht
    let f : ℝ → ℝ := fun s => 1 - s + s ^ 2 / 2 - Real.exp (-s)
    have hf : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt f (-1 + s + Real.exp (-s)) s := by
      intro s _
      have hd1 : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2) (-1 + s) s := by
        have := ((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)).fun_add
          ((hasDerivAt_pow 2 s).div_const 2)
        convert this using 1; norm_num
      convert hd1.fun_sub (hd_exp s) using 1; ring
    have hmono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s hs => (hf s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hf s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs => by rw [(hf s (interior_subset hs)).deriv]; linarith [h1 s (interior_subset hs)])
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    simp only [f] at h0; norm_num at h0; linarith
  have h3 : ∀ t : ℝ, 0 ≤ t → 1 - t + t ^ 2 / 2 - t ^ 3 / 6 ≤ Real.exp (-t) := by
    intro t ht
    let f : ℝ → ℝ := fun s => Real.exp (-s) - (1 - s + s ^ 2 / 2 - s ^ 3 / 6)
    have hf : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt f (-Real.exp (-s) + 1 - s + s ^ 2 / 2) s := by
      intro s _
      have hd2 : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2 - s ^ 3 / 6) (-1 + s - s ^ 2 / 2) s := by
        have := (((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)).fun_add
          ((hasDerivAt_pow 2 s).div_const 2)).fun_sub ((hasDerivAt_pow 3 s).div_const 6)
        convert this using 1; norm_num; ring
      convert (hd_exp s).fun_sub hd2 using 1; ring
    have hmono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s hs => (hf s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hf s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs => by rw [(hf s (interior_subset hs)).deriv]; linarith [h2 s (interior_subset hs)])
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    simp only [f] at h0; norm_num at h0; linarith
  have h4 : ∀ t : ℝ, 0 ≤ t → Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 := by
    intro t ht
    let f : ℝ → ℝ := fun s => (1 - s + s ^ 2 / 2 - s ^ 3 / 6 + s ^ 4 / 24) - Real.exp (-s)
    have hf : ∀ s ∈ Set.Ici (0 : ℝ),
        HasDerivAt f (Real.exp (-s) - (1 - s + s ^ 2 / 2 - s ^ 3 / 6)) s := by
      intro s _
      have hd1 : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2 - s ^ 3 / 6 + s ^ 4 / 24)
          (-1 + s - s ^ 2 / 2 + s ^ 3 / 6) s := by
        have := ((((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)).fun_add
          ((hasDerivAt_pow 2 s).div_const 2)).fun_sub ((hasDerivAt_pow 3 s).div_const 6)).fun_add
          ((hasDerivAt_pow 4 s).div_const 24)
        convert this using 1; norm_num; ring
      convert hd1.fun_sub (hd_exp s) using 1; ring
    have hmono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s hs => (hf s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hf s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs => by rw [(hf s (interior_subset hs)).deriv]; linarith [h3 s (interior_subset hs)])
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    simp only [f] at h0; norm_num at h0; linarith
  have h5 : ∀ t : ℝ, 0 ≤ t →
      1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120 ≤ Real.exp (-t) := by
    intro t ht
    let f : ℝ → ℝ := fun s =>
      Real.exp (-s) - (1 - s + s ^ 2 / 2 - s ^ 3 / 6 + s ^ 4 / 24 - s ^ 5 / 120)
    have hf : ∀ s ∈ Set.Ici (0 : ℝ),
        HasDerivAt f ((1 - s + s ^ 2 / 2 - s ^ 3 / 6 + s ^ 4 / 24) - Real.exp (-s)) s := by
      intro s _
      have hd2 : HasDerivAt
          (fun s : ℝ => 1 - s + s ^ 2 / 2 - s ^ 3 / 6 + s ^ 4 / 24 - s ^ 5 / 120)
          (-1 + s - s ^ 2 / 2 + s ^ 3 / 6 - s ^ 4 / 24) s := by
        have := (((((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)).fun_add
          ((hasDerivAt_pow 2 s).div_const 2)).fun_sub ((hasDerivAt_pow 3 s).div_const 6)).fun_add
          ((hasDerivAt_pow 4 s).div_const 24)).fun_sub ((hasDerivAt_pow 5 s).div_const 120)
        convert this using 1; norm_num; ring
      convert (hd_exp s).fun_sub hd2 using 1; ring
    have hmono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s hs => (hf s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hf s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs => by rw [(hf s (interior_subset hs)).deriv]; linarith [h4 s (interior_subset hs)])
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    simp only [f] at h0; norm_num at h0; linarith
  exact ⟨h5 y hy, h4 y hy⟩

/-- Repeated outward-rounded squaring of a nonnegative fixed-point interval `k` times. -/
def squareLoop (k : ℕ) (lo hi : ℤ) : QIv :=
  match k with
  | 0 => ⟨lo, hi⟩
  | n + 1 => squareLoop n (rdownDiv (lo * lo) qScale) (rupDiv (hi * hi) qScale)

lemma squareLoop_lo_nonneg (k : ℕ) {lo hi : ℤ} (hlo0 : 0 ≤ lo) :
    0 ≤ (squareLoop k lo hi).lo := by
  induction k generalizing lo hi with
  | zero => exact hlo0
  | succ n ih =>
    unfold squareLoop
    exact ih (rdownDiv_nonneg (mul_nonneg hlo0 hlo0) (le_of_lt qScale_pos))

lemma mem_squareLoop (k : ℕ) {lo hi : ℤ} {z : ℝ}
    (hlo0 : 0 ≤ lo) (hlo : (lo : ℝ) / (qScale : ℝ) ≤ z) (hhi : z ≤ (hi : ℝ) / (qScale : ℝ)) :
    (squareLoop k lo hi).mem (z ^ (2 ^ k)) := by
  have hS : (0 : ℝ) < (qScale : ℝ) := qScale_pos_real
  induction k generalizing lo hi z with
  | zero =>
    simpa [squareLoop, QIv.mem] using ⟨hlo, hhi⟩
  | succ n ih =>
    simp only [squareLoop]
    have hlo0R : (0 : ℝ) ≤ (lo : ℝ) / (qScale : ℝ) := div_nonneg (by exact_mod_cast hlo0) hS.le
    have hz0 : 0 ≤ z := le_trans hlo0R hlo
    have hlo0' : 0 ≤ rdownDiv (lo * lo) qScale :=
      rdownDiv_nonneg (mul_nonneg hlo0 hlo0) (le_of_lt qScale_pos)
    have hlo' : (rdownDiv (lo * lo) qScale : ℝ) / (qScale : ℝ) ≤ z ^ 2 := by
      have h1 := rdownDiv_le (a := lo * lo) qScale_pos
      have h2 : ((lo : ℝ) / (qScale : ℝ)) * ((lo : ℝ) / (qScale : ℝ)) ≤ z * z :=
        mul_le_mul hlo hlo hlo0R hz0
      calc (rdownDiv (lo * lo) qScale : ℝ) / (qScale : ℝ)
          ≤ (((lo * lo : ℤ) : ℝ) / (qScale : ℝ)) / (qScale : ℝ) :=
            div_le_div_of_nonneg_right h1 hS.le
        _ = ((lo : ℝ) / (qScale : ℝ)) * ((lo : ℝ) / (qScale : ℝ)) := by push_cast; ring
        _ ≤ z * z := h2
        _ = z ^ 2 := (sq z).symm
    have hhi' : z ^ 2 ≤ (rupDiv (hi * hi) qScale : ℝ) / (qScale : ℝ) := by
      have h1 := le_rupDiv (a := hi * hi) qScale_pos
      have hhi0R : 0 ≤ (hi : ℝ) / (qScale : ℝ) := le_trans hz0 hhi
      have h2 : z * z ≤ ((hi : ℝ) / (qScale : ℝ)) * ((hi : ℝ) / (qScale : ℝ)) :=
        mul_le_mul hhi hhi hz0 hhi0R
      calc z ^ 2 = z * z := sq z
        _ ≤ ((hi : ℝ) / (qScale : ℝ)) * ((hi : ℝ) / (qScale : ℝ)) := h2
        _ = (((hi * hi : ℤ) : ℝ) / (qScale : ℝ)) / (qScale : ℝ) := by push_cast; ring
        _ ≤ (rupDiv (hi * hi) qScale : ℝ) / (qScale : ℝ) :=
            div_le_div_of_nonneg_right h1 hS.le
    have hpow : z ^ (2 ^ (n + 1)) = (z ^ 2) ^ (2 ^ n) := by
      rw [← pow_mul, mul_comm, ← pow_succ]
    rw [hpow]
    exact ih hlo0' hlo' hhi'

/-- Kernel-computable fixed-point enclosure for `Real.exp (-x)` on `x ∈ I` (`I.lo ≥ 0`). -/
def QIv.expNeg (k : ℕ) (I : QIv) : QIv :=
  let D : ℤ := (2 ^ k : ℕ)
  let yLo : ℤ := rdownDiv I.lo D
  let yHi : ℤ := rupDiv I.hi D
  let Zhi : QIv := QIv.point yHi
  let zh2 := Zhi.mul Zhi
  let zh3 := zh2.mul Zhi
  let zh4 := zh2.mul zh2
  let zh5 := zh4.mul Zhi
  let tLo := ((((QIv.one.sub Zhi).add (zh2.divNat 2)).sub (zh3.divNat 6)).add
    (zh4.divNat 24)).sub (zh5.divNat 120)
  let Zlo : QIv := QIv.point yLo
  let zl2 := Zlo.mul Zlo
  let zl3 := zl2.mul Zlo
  let zl4 := zl2.mul zl2
  let tHi := (((QIv.one.sub Zlo).add (zl2.divNat 2)).sub (zl3.divNat 6)).add (zl4.divNat 24)
  squareLoop k (max 0 tLo.lo) tHi.hi

lemma QIv.expNeg_lo_nonneg (k : ℕ) (I : QIv) : 0 ≤ (QIv.expNeg k I).lo := by
  unfold QIv.expNeg
  exact squareLoop_lo_nonneg k (le_max_left 0 _)

lemma QIv.mem_expNeg (k : ℕ) {I : QIv} {x : ℝ} (hx : I.mem x) (hI : 0 ≤ I.lo) :
    (QIv.expNeg k I).mem (Real.exp (-x)) := by
  unfold QIv.expNeg
  dsimp only
  have hS : (0 : ℝ) < (qScale : ℝ) := qScale_pos_real
  have hDZ : (0 : ℤ) < ((2 ^ k : ℕ) : ℤ) := by positivity
  have hDR : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  set D : ℤ := ((2 ^ k : ℕ) : ℤ)
  set yLo : ℤ := rdownDiv I.lo D
  set yHi : ℤ := rupDiv I.hi D
  set yLoR : ℝ := (yLo : ℝ) / (qScale : ℝ)
  set yHiR : ℝ := (yHi : ℝ) / (qScale : ℝ)
  set z : ℝ := Real.exp (-(x / ((2 ^ k : ℕ) : ℝ)))
  have hz_eq : z ^ (2 ^ k) = Real.exp (-x) := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp [ne_of_gt hDR]
  rw [← hz_eq]
  have hyLo_nn : 0 ≤ yLoR := by
    apply div_nonneg _ hS.le
    have : 0 ≤ rdownDiv I.lo D := rdownDiv_nonneg hI (le_of_lt hDZ)
    exact_mod_cast this
  have hyLo_le : yLoR ≤ x / ((2 ^ k : ℕ) : ℝ) := by
    have h1 := rdownDiv_le (a := I.lo) hDZ
    calc yLoR = (rdownDiv I.lo D : ℝ) / (qScale : ℝ) := rfl
      _ ≤ ((I.lo : ℝ) / (D : ℝ)) / (qScale : ℝ) := div_le_div_of_nonneg_right h1 hS.le
      _ = ((I.lo : ℝ) / (qScale : ℝ)) / ((2 ^ k : ℕ) : ℝ) := by simp [D]; ring
      _ ≤ x / ((2 ^ k : ℕ) : ℝ) := div_le_div_of_nonneg_right hx.1 hDR.le
  have hle_yHi : x / ((2 ^ k : ℕ) : ℝ) ≤ yHiR := by
    have h1 := le_rupDiv (a := I.hi) hDZ
    calc x / ((2 ^ k : ℕ) : ℝ)
        ≤ ((I.hi : ℝ) / (qScale : ℝ)) / ((2 ^ k : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hx.2 hDR.le
      _ = ((I.hi : ℝ) / (D : ℝ)) / (qScale : ℝ) := by simp [D]; ring
      _ ≤ (rupDiv I.hi D : ℝ) / (qScale : ℝ) := div_le_div_of_nonneg_right h1 hS.le
      _ = yHiR := rfl
  have hyHi_nn : 0 ≤ yHiR := le_trans hyLo_nn (le_trans hyLo_le hle_yHi)
  have hZhi : (QIv.point yHi).mem yHiR := QIv.mem_point yHi
  have hzh2 : ((QIv.point yHi).mul (QIv.point yHi)).mem (yHiR ^ 2) := by
    simpa [sq] using QIv.mem_mul hZhi hZhi
  have hzh3 : (((QIv.point yHi).mul (QIv.point yHi)).mul (QIv.point yHi)).mem (yHiR ^ 3) := by
    have := QIv.mem_mul hzh2 hZhi; rwa [show yHiR ^ 2 * yHiR = yHiR ^ 3 by ring] at this
  have hzh4 : (((QIv.point yHi).mul (QIv.point yHi)).mul
      ((QIv.point yHi).mul (QIv.point yHi))).mem (yHiR ^ 4) := by
    have := QIv.mem_mul hzh2 hzh2; rwa [show yHiR ^ 2 * yHiR ^ 2 = yHiR ^ 4 by ring] at this
  have hzh5 : ((((QIv.point yHi).mul (QIv.point yHi)).mul
      ((QIv.point yHi).mul (QIv.point yHi))).mul (QIv.point yHi)).mem (yHiR ^ 5) := by
    have := QIv.mem_mul hzh4 hZhi; rwa [show yHiR ^ 4 * yHiR = yHiR ^ 5 by ring] at this
  have htLo_mem :=
    QIv.mem_sub
      (QIv.mem_add
        (QIv.mem_sub
          (QIv.mem_add (QIv.mem_sub QIv.mem_one hZhi) (QIv.mem_divNat hzh2 (by norm_num : 0 < 2)))
          (QIv.mem_divNat hzh3 (by norm_num : 0 < 6)))
        (QIv.mem_divNat hzh4 (by norm_num : 0 < 24)))
      (QIv.mem_divNat hzh5 (by norm_num : 0 < 120))
  have hZlo : (QIv.point yLo).mem yLoR := QIv.mem_point yLo
  have hzl2 : ((QIv.point yLo).mul (QIv.point yLo)).mem (yLoR ^ 2) := by
    simpa [sq] using QIv.mem_mul hZlo hZlo
  have hzl3 : (((QIv.point yLo).mul (QIv.point yLo)).mul (QIv.point yLo)).mem (yLoR ^ 3) := by
    have := QIv.mem_mul hzl2 hZlo; rwa [show yLoR ^ 2 * yLoR = yLoR ^ 3 by ring] at this
  have hzl4 : (((QIv.point yLo).mul (QIv.point yLo)).mul
      ((QIv.point yLo).mul (QIv.point yLo))).mem (yLoR ^ 4) := by
    have := QIv.mem_mul hzl2 hzl2; rwa [show yLoR ^ 2 * yLoR ^ 2 = yLoR ^ 4 by ring] at this
  have htHi_mem :=
    QIv.mem_add
      (QIv.mem_sub
        (QIv.mem_add (QIv.mem_sub QIv.mem_one hZlo) (QIv.mem_divNat hzl2 (by norm_num : 0 < 2)))
        (QIv.mem_divNat hzl3 (by norm_num : 0 < 6)))
      (QIv.mem_divNat hzl4 (by norm_num : 0 < 24))
  apply mem_squareLoop k (le_max_left 0 _)
  · rw [div_le_iff₀ hS, Int.cast_max, Int.cast_zero]
    apply max_le (mul_nonneg (le_of_lt (Real.exp_pos _)) hS.le)
    rw [← div_le_iff₀ hS]
    have hmono : Real.exp (-yHiR) ≤ z := Real.exp_le_exp.mpr (by linarith)
    have htay := (exp_neg_taylor_bounds hyHi_nn).1
    have hlo := htLo_mem.1
    norm_num at hlo
    exact le_trans hlo (le_trans htay hmono)
  · have hmono : z ≤ Real.exp (-yLoR) := Real.exp_le_exp.mpr (by linarith)
    have htay := (exp_neg_taylor_bounds hyLo_nn).2
    have hhi := htHi_mem.2
    norm_num at hhi
    exact le_trans (le_trans hmono htay) hhi

/-- Point enclosure for `Real.exp (a / qScale)` for arbitrary signed `a : ℤ`. -/
def QIv.expPointWithOk (k : ℕ) (a : ℤ) : QIv × Bool :=
  if a ≤ 0 then
    (QIv.expNeg k ⟨-a, -a⟩, true)
  else
    let E := QIv.expNeg k ⟨a, a⟩
    (QIv.divPosNonneg QIv.one E, decide (0 < E.lo))

lemma QIv.mem_expPoint (k : ℕ) (a : ℤ)
    (hok : (QIv.expPointWithOk k a).2 = true) :
    (QIv.expPointWithOk k a).1.mem (Real.exp ((a : ℝ) / (qScale : ℝ))) := by
  unfold QIv.expPointWithOk at hok ⊢
  by_cases ha : a ≤ 0
  · simp only [ha, ↓reduceIte]
    have hmem : (⟨-a, -a⟩ : QIv).mem (-((a : ℝ) / (qScale : ℝ))) := by
      unfold QIv.mem; push_cast; rw [neg_div]; exact ⟨le_rfl, le_rfl⟩
    have hexp := QIv.mem_expNeg k hmem (show (0 : ℤ) ≤ -a by omega)
    simpa [neg_neg] using hexp
  · simp only [ha, ↓reduceIte] at hok ⊢
    have hEpos : 0 < (QIv.expNeg k ⟨a, a⟩).lo := of_decide_eq_true hok
    have hmem : (⟨a, a⟩ : QIv).mem ((a : ℝ) / (qScale : ℝ)) := ⟨le_rfl, le_rfl⟩
    have hE := QIv.mem_expNeg k hmem (show (0 : ℤ) ≤ a by omega)
    have hdiv := QIv.mem_divPosNonneg QIv.mem_one hE (le_of_lt qScale_pos) hEpos
    have heq : (1 : ℝ) / Real.exp (-((a : ℝ) / (qScale : ℝ))) = Real.exp ((a : ℝ) / (qScale : ℝ)) := by
      rw [Real.exp_neg, one_div, inv_inv]
    rwa [heq] at hdiv

/-- General signed-interval enclosure for `Real.exp x` on `x ∈ I`. -/
def QIv.expAnyWithOk (k : ℕ) (I : QIv) : QIv × Bool :=
  let (L, okL) := QIv.expPointWithOk k I.lo
  let (H, okH) := QIv.expPointWithOk k I.hi
  (⟨L.lo, H.hi⟩, okL && okH)

lemma QIv.mem_expAny (k : ℕ) {I : QIv} {x : ℝ} (hx : I.mem x)
    (hok : (QIv.expAnyWithOk k I).2 = true) :
    (QIv.expAnyWithOk k I).1.mem (Real.exp x) := by
  unfold QIv.expAnyWithOk at hok ⊢
  dsimp only at hok ⊢
  rw [Bool.and_eq_true] at hok
  have hL := QIv.mem_expPoint k I.lo hok.1
  have hH := QIv.mem_expPoint k I.hi hok.2
  exact ⟨le_trans hL.1 (Real.exp_le_exp.mpr hx.1), le_trans (Real.exp_le_exp.mpr hx.2) hH.2⟩

/-! ### 5. Shift-Invariant Certified `softmax` -/

/-- Unnormalized shifted exponentials `exp (v_i - M)` for `M = max_j (V j).hi`. -/
def softmaxExps {n : ℕ} [NeZero n] (k : ℕ) (V : Fin n → QIv) : Fin n → QIv :=
  let M := maxFinHi V
  fun j => QIv.expNeg k ⟨M - (V j).hi, M - (V j).lo⟩

/-- Shift-invariant certified `softmax` enclosure together with denominator lower bound `Z.lo`. -/
def softmaxQIvWithDen {n : ℕ} [NeZero n] (k : ℕ) (V : Fin n → QIv) : (Fin n → QIv) × ℤ :=
  let E := softmaxExps k V
  let Z := sumFinQIv E
  (fun i => QIv.divPosNonneg (E i) Z, Z.lo)

/-- Shift-invariant certified `softmax` enclosure. -/
def softmaxQIv {n : ℕ} [NeZero n] (k : ℕ) (V : Fin n → QIv) : Fin n → QIv :=
  (softmaxQIvWithDen k V).1

lemma mem_softmaxQIv {n : ℕ} [NeZero n] (k : ℕ) {V : Fin n → QIv} {v : Fin n → ℝ}
    (hV : ∀ j : Fin n, (V j).mem (v j))
    (hden : 0 < (softmaxQIvWithDen k V).2) (i : Fin n) :
    (softmaxQIv k V i).mem (softmax v i) := by
  set M : ℤ := maxFinHi V
  set c : ℝ := (M : ℝ) / (qScale : ℝ)
  have hE : ∀ j : Fin n, (softmaxExps k V j).mem (Real.exp (v j - c)) := by
    intro j
    unfold softmaxExps
    have hD_lo : 0 ≤ M - (V j).hi := sub_nonneg.mpr (hi_le_maxFinHi V j)
    have hD_mem : (⟨M - (V j).hi, M - (V j).lo⟩ : QIv).mem (c - v j) := by
      unfold QIv.mem
      push_cast
      rw [sub_div, sub_div]
      exact ⟨sub_le_sub_left (hV j).2 c, sub_le_sub_left (hV j).1 c⟩
    have hexp := QIv.mem_expNeg k hD_mem hD_lo
    rwa [neg_sub] at hexp
  have hZ : (sumFinQIv (softmaxExps k V)).mem (∑ j : Fin n, Real.exp (v j - c)) :=
    mem_sumFinQIv hE
  have hEi_nn : 0 ≤ (softmaxExps k V i).lo := QIv.expNeg_lo_nonneg k _
  have hZ_pos : 0 < (sumFinQIv (softmaxExps k V)).lo := hden
  have hdiv := QIv.mem_divPosNonneg (hE i) hZ hEi_nn hZ_pos
  have hshift : softmax v i = Real.exp (v i - c) / ∑ j : Fin n, Real.exp (v j - c) := by
    have h := congrFun (softmax_shift_invariant v (-c)) i
    simpa [softmax, sub_eq_add_neg] using h.symm
  rw [hshift]
  exact hdiv

end LogitQRE2
