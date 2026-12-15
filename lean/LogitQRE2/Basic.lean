import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Data.Matrix.Block

/-!
# Logit Quantal Response Equilibrium v2: Core Definitions

Author: Ivan Bešević (Independent Researcher, ORCID: 0009-0004-4124-1465)

First-principles definitions for:
- `BimatrixGame`, probability vectors (`IsProbVec`), and the `softmax` map
- Heterogeneous and homogeneous Logit QRE (`IsLogitQREHet`, `IsLogitQRE`) and
  Jacobian regularity (`qreJacobian`, `IsRegularLogitQREHet`, `IsRegularLogitQRE`)
- Nash equilibria (`IsNash`) and 1-round strict dominance for both players (`StrictDomBoth`)
- Unnormalized exponential fixed-point systems (`UnnormalizedFixedPoint`, `unnormF`,
  `unnormDF`, `IsRegularUnnormFP`)
- Jeffreys (symmetrized KL) divergence (`JeffreysDiv`) and its softmax identity
-/

namespace LogitQRE2

open Matrix Finset

/-- A finite `m × n` real bimatrix game `(A, B)`. -/
structure BimatrixGame (m n : ℕ) where
  A : Matrix (Fin m) (Fin n) ℝ
  B : Matrix (Fin m) (Fin n) ℝ

/-- A real vector `p : Fin n → ℝ` is a probability distribution on `Fin n`. -/
def IsProbVec {n : ℕ} (p : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- The standard softmax (logit choice) map on `Fin n → ℝ`. -/
noncomputable def softmax {n : ℕ} (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i => Real.exp (v i) / ∑ j, Real.exp (v j)

lemma sum_exp_pos {n : ℕ} [Nonempty (Fin n)] (v : Fin n → ℝ) :
    0 < ∑ j : Fin n, Real.exp (v j) := by
  obtain ⟨i₀⟩ := ‹Nonempty (Fin n)›
  exact Finset.sum_pos (fun j _ => Real.exp_pos (v j)) ⟨i₀, Finset.mem_univ i₀⟩

lemma softmax_pos {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    0 < softmax v i := by
  have : Nonempty (Fin n) := ⟨i⟩
  exact div_pos (Real.exp_pos (v i)) (sum_exp_pos v)

lemma softmax_nonneg {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    0 ≤ softmax v i :=
  (softmax_pos v i).le

lemma softmax_sum_one {n : ℕ} [Nonempty (Fin n)] (v : Fin n → ℝ) :
    ∑ i : Fin n, softmax v i = 1 := by
  unfold softmax
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (sum_exp_pos v))

lemma softmax_isProbVec {n : ℕ} [Nonempty (Fin n)] (v : Fin n → ℝ) :
    IsProbVec (softmax v) :=
  ⟨softmax_nonneg v, softmax_sum_one v⟩

lemma softmax_shift_invariant {n : ℕ} (v : Fin n → ℝ) (c : ℝ) :
    softmax (fun i => v i + c) = softmax v := by
  funext i
  unfold softmax
  have hexp : ∀ j : Fin n, Real.exp (v j + c) = Real.exp (v j) * Real.exp c :=
    fun j => Real.exp_add (v j) c
  simp_rw [hexp, ← Finset.sum_mul]
  exact mul_div_mul_right _ _ (ne_of_gt (Real.exp_pos c))

lemma softmax_ratio {n : ℕ} (v : Fin n → ℝ) (i j : Fin n) :
    softmax v i / softmax v j = Real.exp (v i - v j) := by
  have : Nonempty (Fin n) := ⟨i⟩
  unfold softmax
  have hZ : ∑ k : Fin n, Real.exp (v k) ≠ 0 := ne_of_gt (sum_exp_pos v)
  rw [div_div_div_cancel_right₀ hZ, Real.exp_sub]

lemma log_softmax {n : ℕ} [Nonempty (Fin n)] (v : Fin n → ℝ) (i : Fin n) :
    Real.log (softmax v i) = v i - Real.log (∑ j : Fin n, Real.exp (v j)) := by
  unfold softmax
  rw [Real.log_div (ne_of_gt (Real.exp_pos (v i))) (ne_of_gt (sum_exp_pos v)), Real.log_exp]

/-! ### Bimatrix Game Equilibria, Strict Dominance, and Regularity -/

/-- Heterogeneous-precision Logit QRE of a bimatrix game `(A, B)`. -/
def IsLogitQREHet {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (lam1 lam2 : ℝ) (p : Fin m → ℝ) (q : Fin n → ℝ) : Prop :=
  p = softmax (lam1 • A.mulVec q) ∧ q = softmax (lam2 • Bᵀ.mulVec p)

/-- Standard (homogeneous-precision) Logit QRE of a bimatrix game `(A, B)`. -/
def IsLogitQRE {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (lam : ℝ) (p : Fin m → ℝ) (q : Fin n → ℝ) : Prop :=
  IsLogitQREHet A B lam lam p q

/-- Nash equilibrium of a bimatrix game `(A, B)`. -/
def IsNash {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m → ℝ) (q : Fin n → ℝ) : Prop :=
  IsProbVec p ∧ IsProbVec q ∧
    (∀ i : Fin m, A.mulVec q i ≤ p ⬝ᵥ A.mulVec q) ∧
    (∀ j : Fin n, Bᵀ.mulVec p j ≤ q ⬝ᵥ Bᵀ.mulVec p)

/-- Row `i₀` strictly dominates row `i₁` for Player 1 in payoff matrix `A`. -/
def StrictlyDominatesRow {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (i₀ i₁ : Fin m) : Prop :=
  ∀ j : Fin n, A i₁ j < A i₀ j

/-- Column `j₀` strictly dominates column `j₁` for Player 2 in payoff matrix `B`. -/
def StrictlyDominatesCol {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    (j₀ j₁ : Fin n) : Prop :=
  ∀ i : Fin m, B i j₁ < B i j₀

/-- 1-round strict dominance for BOTH players simultaneously: action `i₀` strictly dominates
    every other row of `A`, and action `j₀` strictly dominates every other column of `B`. -/
def StrictDomBoth {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (i₀ : Fin m) (j₀ : Fin n) : Prop :=
  (∀ i : Fin m, i ≠ i₀ → StrictlyDominatesRow A i₀ i) ∧
  (∀ j : Fin n, j ≠ j₀ → StrictlyDominatesCol B j₀ j)

/-- Pure strategy indicator vector `e_{i₀}` on `Fin m`. -/
def pureVec {m : ℕ} (i₀ : Fin m) : Fin m → ℝ :=
  fun i => if i = i₀ then 1 else 0

/-- A strictly dominated row receives zero probability in any Nash equilibrium. -/
lemma nash_strictlyDominatedRow_eq_zero {m n : ℕ} [Nonempty (Fin n)]
    {A B : Matrix (Fin m) (Fin n) ℝ} {p : Fin m → ℝ} {q : Fin n → ℝ}
    (hN : IsNash A B p q) {i₀ i₁ : Fin m} (hdom : StrictlyDominatesRow A i₀ i₁) :
    p i₁ = 0 := by
  rcases hN with ⟨⟨hp_nn, hp_sum⟩, ⟨hq_nn, hq_sum⟩, hp_br, _⟩
  have hstrict : A.mulVec q i₁ < A.mulVec q i₀ := by
    simp only [Matrix.mulVec, dotProduct]
    have hle : ∀ j ∈ (Finset.univ : Finset (Fin n)), A i₁ j * q j ≤ A i₀ j * q j :=
      fun j _ => mul_le_mul_of_nonneg_right (hdom j).le (hq_nn j)
    have hex : ∃ j ∈ (Finset.univ : Finset (Fin n)), A i₁ j * q j < A i₀ j * q j := by
      by_contra h
      push Not at h
      have hq0 : ∀ j : Fin n, q j = 0 := by
        intro j
        by_contra hqj
        have hpos : 0 < q j := lt_of_le_of_ne (hq_nn j) (Ne.symm hqj)
        have hlt := mul_lt_mul_of_pos_right (hdom j) hpos
        linarith [h j (Finset.mem_univ j)]
      simp [hq0] at hq_sum
    exact Finset.sum_lt_sum hle hex
  by_contra hpi1
  have hpi1_pos : 0 < p i₁ := lt_of_le_of_ne (hp_nn i₁) (Ne.symm hpi1)
  have hgap_nn : ∀ i : Fin m, 0 ≤ p i * (p ⬝ᵥ A.mulVec q - A.mulVec q i) :=
    fun i => mul_nonneg (hp_nn i) (sub_nonneg.mpr (hp_br i))
  have hgap_pos : 0 < p i₁ * (p ⬝ᵥ A.mulVec q - A.mulVec q i₁) :=
    mul_pos hpi1_pos (sub_pos.mpr (lt_of_lt_of_le hstrict (hp_br i₀)))
  have hsum_pos : 0 < ∑ i : Fin m, p i * (p ⬝ᵥ A.mulVec q - A.mulVec q i) :=
    Finset.sum_pos' (fun i _ => hgap_nn i) ⟨i₁, Finset.mem_univ i₁, hgap_pos⟩
  have hsum_zero : ∑ i : Fin m, p i * (p ⬝ᵥ A.mulVec q - A.mulVec q i) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]
    change p ⬝ᵥ A.mulVec q - p ⬝ᵥ A.mulVec q = 0
    ring
  linarith

/-- A strictly dominated column receives zero probability in any Nash equilibrium. -/
lemma nash_strictlyDominatedCol_eq_zero {m n : ℕ} [Nonempty (Fin m)]
    {A B : Matrix (Fin m) (Fin n) ℝ} {p : Fin m → ℝ} {q : Fin n → ℝ}
    (hN : IsNash A B p q) {j₀ j₁ : Fin n} (hdom : StrictlyDominatesCol B j₀ j₁) :
    q j₁ = 0 := by
  have hN' : IsNash Bᵀ Aᵀ q p := by
    rcases hN with ⟨hp, hq, hbr1, hbr2⟩
    refine ⟨hq, hp, hbr2, ?_⟩
    simpa [Matrix.transpose_transpose] using hbr1
  exact nash_strictlyDominatedRow_eq_zero hN' (fun i => hdom i)

/-- Under 1-round strict dominance for both players (`StrictDomBoth A B i₀ j₀`),
    `(pureVec i₀, pureVec j₀)` is the unique Nash equilibrium. -/
theorem strictDomBoth_unique_nash {m n : ℕ}
    {A B : Matrix (Fin m) (Fin n) ℝ} {i₀ : Fin m} {j₀ : Fin n}
    (hdom : StrictDomBoth A B i₀ j₀) (p : Fin m → ℝ) (q : Fin n → ℝ) :
    IsNash A B p q ↔ p = pureVec i₀ ∧ q = pureVec j₀ := by
  have : Nonempty (Fin m) := ⟨i₀⟩
  have : Nonempty (Fin n) := ⟨j₀⟩
  constructor
  · intro hN
    have hp_zero : ∀ i : Fin m, i ≠ i₀ → p i = 0 :=
      fun i hi => nash_strictlyDominatedRow_eq_zero hN (hdom.1 i hi)
    have hq_zero : ∀ j : Fin n, j ≠ j₀ → q j = 0 :=
      fun j hj => nash_strictlyDominatedCol_eq_zero hN (hdom.2 j hj)
    have hp0 : p i₀ = 1 := by
      have hsum := hN.1.2
      rw [Finset.sum_eq_single i₀ (fun i _ hi => hp_zero i hi) (by simp)] at hsum
      exact hsum
    have hq0 : q j₀ = 1 := by
      have hsum := hN.2.1.2
      rw [Finset.sum_eq_single j₀ (fun j _ hj => hq_zero j hj) (by simp)] at hsum
      exact hsum
    constructor
    · ext i; unfold pureVec; split_ifs with hi
      · subst hi; exact hp0
      · exact hp_zero i hi
    · ext j; unfold pureVec; split_ifs with hj
      · subst hj; exact hq0
      · exact hq_zero j hj
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro i; unfold pureVec; split_ifs <;> norm_num
    · simp [pureVec]
    · intro j; unfold pureVec; split_ifs <;> norm_num
    · simp [pureVec]
    · intro i
      have hmv : ∀ k : Fin m, A.mulVec (pureVec j₀) k = A k j₀ := by
        intro k
        simp [Matrix.mulVec, dotProduct, pureVec]
      have hdot : pureVec i₀ ⬝ᵥ A.mulVec (pureVec j₀) = A i₀ j₀ := by
        simp [dotProduct, pureVec, hmv]
      rw [hmv i, hdot]
      by_cases hi : i = i₀
      · subst hi; exact le_rfl
      · exact (hdom.1 i hi j₀).le
    · intro j
      have hmv : ∀ k : Fin n, Bᵀ.mulVec (pureVec i₀) k = B i₀ k := by
        intro k
        simp [Matrix.mulVec, dotProduct, pureVec]
      have hdot : pureVec j₀ ⬝ᵥ Bᵀ.mulVec (pureVec i₀) = B i₀ j₀ := by
        simp [dotProduct, pureVec, hmv]
      rw [hmv j, hdot]
      by_cases hj : j = j₀
      · subst hj; exact le_rfl
      · exact (hdom.2 j hj i₀).le

/-! ### Softmax Jacobian and Regularity of Logit QRE -/

/-- The Jacobian matrix `diag(x) - x xᵀ` of `softmax` evaluated at `x = softmax v`. -/
def softmaxJac {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i k => x i * ((if i = k then (1 : ℝ) else 0) - x k)

lemma softmaxJac_mulVec {n : ℕ} (x w : Fin n → ℝ) (i : Fin n) :
    (softmaxJac x).mulVec w i = x i * (w i - ∑ k : Fin n, x k * w k) := by
  simp only [Matrix.mulVec, dotProduct, softmaxJac]
  have h1 : ∑ k : Fin n, x i * ((if i = k then (1 : ℝ) else 0) - x k) * w k
      = x i * ∑ k : Fin n, ((if i = k then (1 : ℝ) else 0) * w k - x k * w k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [h1, Finset.sum_sub_distrib]
  congr 1
  simp

/-- The exact `(m + n) × (m + n)` Jacobian matrix of the Logit QRE residual map at `(p, q)`. -/
def qreJacobian {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (lam1 lam2 : ℝ) (p : Fin m → ℝ) (q : Fin n → ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  Matrix.fromBlocks
    (1 : Matrix (Fin m) (Fin m) ℝ)
    (-(lam1 • (softmaxJac p * A)))
    (-(lam2 • (softmaxJac q * Bᵀ)))
    (1 : Matrix (Fin n) (Fin n) ℝ)

/-- A heterogeneous Logit QRE `(p, q)` is regular if `det (qreJacobian A B lam1 lam2 p q) ≠ 0`. -/
def IsRegularLogitQREHet {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (lam1 lam2 : ℝ) (p : Fin m → ℝ) (q : Fin n → ℝ) : Prop :=
  IsLogitQREHet A B lam1 lam2 p q ∧ (qreJacobian A B lam1 lam2 p q).det ≠ 0

/-- A homogeneous Logit QRE `(p, q)` is regular if `det (qreJacobian A B lam lam p q) ≠ 0`. -/
def IsRegularLogitQRE {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (lam : ℝ) (p : Fin m → ℝ) (q : Fin n → ℝ) : Prop :=
  IsRegularLogitQREHet A B lam lam p q

/-- Kernel criterion for Jacobian regularity: if `J *ᵥ z = 0 → z = 0`, then `J.det ≠ 0`. -/
lemma det_ne_zero_of_mulVec_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Matrix ι ι ℝ) (hker : ∀ z : ι → ℝ, J.mulVec z = 0 → z = 0) :
    J.det ≠ 0 := by
  have hinj : Function.Injective (Matrix.toLin' J) := by
    intro x y hxy
    have hsub : J.mulVec (x - y) = 0 := by
      rw [Matrix.mulVec_sub]
      exact sub_eq_zero.mpr hxy
    exact sub_eq_zero.mp (hker (x - y) hsub)
  have hbij : Function.Bijective (Matrix.toLin' J) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) := LinearEquiv.ofBijective (Matrix.toLin' J) hbij
  let K : Matrix ι ι ℝ := LinearMap.toMatrix' (e.symm : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
  have hKJ : K * J = 1 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    change (K * J).mulVec v = (1 : Matrix ι ι ℝ).mulVec v
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
    have hK : K.mulVec (J.mulVec v) = e.symm (e v) := by
      change Matrix.toLin' K (Matrix.toLin' J v) = e.symm (e v)
      simp [K, e]
    rw [hK, e.symm_apply_apply]
  have hdet : K.det * J.det = 1 := by
    rw [← Matrix.det_mul, hKJ, Matrix.det_one]
  intro hJ
  rw [hJ, mul_zero] at hdet
  exact zero_ne_one hdet

/-! ### Unnormalized Exponential Fixed Points -/

/-- Unnormalized exponential fixed-point system
    `x_i = exp ((A *ᵥ y)_i)` and `y_j = exp ((Bᵀ *ᵥ x)_j)`. -/
def UnnormalizedFixedPoint {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin m → ℝ) (y : Fin n → ℝ) : Prop :=
  (∀ i : Fin m, x i = Real.exp (A.mulVec y i)) ∧
  (∀ j : Fin n, y j = Real.exp (Bᵀ.mulVec x j))

/-- Companion vector `y(u) = exp (Bᵀ *ᵥ exp u)` in log coordinates `u = log x`. -/
noncomputable def unnormY {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin m → ℝ) : Fin n → ℝ :=
  fun j => Real.exp (Bᵀ.mulVec (fun k => Real.exp (u k)) j)

/-- Reduced log-coordinate map `unnormF A B u = u - A *ᵥ exp (Bᵀ *ᵥ exp u)`. -/
noncomputable def unnormF {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin m → ℝ) : Fin m → ℝ :=
  fun i => u i - A.mulVec (unnormY B u) i

/-- Exact Jacobian of `unnormF`: `I - A * diag(y) * Bᵀ * diag(x)`. -/
noncomputable def unnormDF {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i k =>
    (if i = k then (1 : ℝ) else 0) -
      (∑ j : Fin n, A i j * unnormY B u j * B k j) * Real.exp (u k)

/-- A log-coordinate vector `u` is a regular unnormalized exponential fixed point of `(A, B)`. -/
def IsRegularUnnormFP {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) : Prop :=
  unnormF A B u = 0 ∧ (unnormDF A B u).det ≠ 0

lemma unnormF_eq_zero_to_fp {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℝ} {u : Fin m → ℝ}
    (h : unnormF A B u = 0) :
    UnnormalizedFixedPoint A B (fun i => Real.exp (u i)) (unnormY B u) := by
  refine ⟨fun i => ?_, fun _ => rfl⟩
  have hi := congrFun h i
  simp only [unnormF, Pi.zero_apply] at hi
  dsimp only
  rw [sub_eq_zero.mp hi]

/-! ### Jeffreys (Symmetrized KL) Divergence -/

/-- Symmetrized KL (Jeffreys) divergence `∑ i, (p i - p' i) * (log (p i) - log (p' i))`. -/
noncomputable def JeffreysDiv {n : ℕ} (p p' : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (p i - p' i) * (Real.log (p i) - Real.log (p' i))

lemma mul_sub_log_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ (a - b) * (Real.log a - Real.log b) := by
  rcases le_total a b with hab | hba
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hab)
      (sub_nonpos.mpr (Real.log_le_log ha hab))
  · exact mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr (Real.log_le_log hb hba))

lemma mul_sub_log_eq_zero_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a - b) * (Real.log a - Real.log b) = 0 ↔ a = b := by
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h2
    · linarith
    · exact Real.log_injOn_pos ha hb (sub_eq_zero.mp h2)
  · intro h; subst h; simp

lemma JeffreysDiv_nonneg {n : ℕ} {p p' : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i) :
    0 ≤ JeffreysDiv p p' :=
  Finset.sum_nonneg fun i _ => mul_sub_log_nonneg (hp i) (hp' i)

lemma JeffreysDiv_eq_zero_iff {n : ℕ} {p p' : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i) :
    JeffreysDiv p p' = 0 ↔ p = p' := by
  unfold JeffreysDiv
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_sub_log_nonneg (hp i) (hp' i))]
  constructor
  · intro h
    ext i
    exact (mul_sub_log_eq_zero_iff (hp i) (hp' i)).mp (h i (Finset.mem_univ i))
  · intro h i _
    subst h; simp

/-- Fundamental Jeffreys identity for softmax distributions: the log-partition constants vanish! -/
lemma JeffreysDiv_softmax_eq {n : ℕ} (v v' : Fin n → ℝ) :
    JeffreysDiv (softmax v) (softmax v') =
      ∑ i : Fin n, (softmax v i - softmax v' i) * (v i - v' i) := by
  by_cases hn : n = 0
  · subst hn; simp [JeffreysDiv]
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    unfold JeffreysDiv
    set c : ℝ := Real.log (∑ j : Fin n, Real.exp (v j)) -
                 Real.log (∑ j : Fin n, Real.exp (v' j))
    have hterm : ∀ i : Fin n,
        (softmax v i - softmax v' i) * (Real.log (softmax v i) - Real.log (softmax v' i)) =
        (softmax v i - softmax v' i) * (v i - v' i) - (softmax v i - softmax v' i) * c := by
      intro i
      rw [log_softmax v i, log_softmax v' i]
      dsimp only [c]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
      softmax_sum_one v, softmax_sum_one v', sub_self, zero_mul, sub_zero]

end LogitQRE2
