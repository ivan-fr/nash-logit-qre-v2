import LogitQRE2.KrawczykQRE
import LogitQRE2.CertBlocks
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.Monoid

/-!
# Slack-Pinned Block-Multiplicative Lifting & Unconditional Super-`3^n` Theorem

Author: Ivan Bešević (Independent Researcher, ORCID: 0009-0004-4124-1465)

Proves Theorems 3.1 and 3.2 unconditionally in Lean 4.36.0:
1. **Block-Diagonal Unnormalized Product (`unnorm_blockDiag_mul`, `unnorm_blockPow`):**
   Block-diagonal composition of unnormalized exponential blocks multiplies regular
   fixed-point counts exactly (`∏ S_r`) while preserving symmetry and nonpositivity.
2. **Slack-Pinned Lifting (`slack_pin_lift_regular`, `slack_block_lift_regular`):**
   Appending a single slack action with symmetric shift `-ln Z` pins the partition
   function to `Z + O(1)` and lifts all `∏ S_r` regular unnormalized fixed points to
   pairwise distinct strictly regular Logit QREs of the `(N + 1) × (N + 1)` game
   at `λ = 1` (proved rigorously via joint continuity at `ε = 0` + `krawczyk_exists_regular_zero`).
3. **Unconditional Super-`3^n` Asymptotic Theorem (`mu_qre_super_3pow_n`,
   `super_3n_all_n`, `super_3n_beats_anti_identity`):**
   Combining with the formally Krawczyk-certified `b = 3` block (`S(3) = 39`),
   `b = 2` block (`S(2) = 11`), and `b = 1` block (`S(1) = 3`), every `n ≥ 10`
   admits an `n × n` symmetric potential game whose regular Logit QRE count
   strictly exceeds `3^n - 2^(n+1) + 2` (asymptotically `Ω(39^(n/3)) = Ω(3.391211^n)`).
-/

namespace LogitQRE2

open Matrix Finset Set Topology Filter

/-! ### 1. Block-Diagonal Composition of Unnormalized Exponential Blocks -/

/-- Block-diagonal direct sum `diag(A₁, A₂)` on `Fin (m₁ + m₂)`. -/
def blockDiagMat {m₁ m₂ : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin m₁) ℝ) (A₂ : Matrix (Fin m₂) (Fin m₂) ℝ) :
    Matrix (Fin (m₁ + m₂)) (Fin (m₁ + m₂)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A₁ 0 0 A₂)

lemma blockDiagMat_transpose {m₁ m₂ : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin m₁) ℝ) (A₂ : Matrix (Fin m₂) (Fin m₂) ℝ) :
    (blockDiagMat A₁ A₂)ᵀ = blockDiagMat A₁ᵀ A₂ᵀ := by
  ext i j
  simp only [blockDiagMat, Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases h1 : finSumFinEquiv.symm i with i1 | i2 <;>
  rcases h2 : finSumFinEquiv.symm j with j1 | j2 <;>
  simp [Matrix.fromBlocks]

lemma blockDiagMat_nonpos {m₁ m₂ : ℕ}
    {A₁ : Matrix (Fin m₁) (Fin m₁) ℝ} {A₂ : Matrix (Fin m₂) (Fin m₂) ℝ}
    (h1 : ∀ i j, A₁ i j ≤ 0) (h2 : ∀ i j, A₂ i j ≤ 0) :
    ∀ i j, blockDiagMat A₁ A₂ i j ≤ 0 := by
  intro i j
  simp only [blockDiagMat, Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases finSumFinEquiv.symm i with i1 | i2 <;>
  rcases finSumFinEquiv.symm j with j1 | j2 <;>
  simp [Matrix.fromBlocks, h1, h2]

lemma blockDiagMat_det {m₁ m₂ : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin m₁) ℝ) (A₂ : Matrix (Fin m₂) (Fin m₂) ℝ) :
    (blockDiagMat A₁ A₂).det = A₁.det * A₂.det := by
  unfold blockDiagMat
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]

/-- Append two vectors `u₁ : Fin m₁ → ℝ` and `u₂ : Fin m₂ → ℝ` via `finSumFinEquiv`. -/
def vecAppend {m₁ m₂ : ℕ} (u₁ : Fin m₁ → ℝ) (u₂ : Fin m₂ → ℝ) : Fin (m₁ + m₂) → ℝ :=
  fun i => Sum.elim u₁ u₂ (finSumFinEquiv.symm i)

lemma vecAppend_inl {m₁ m₂ : ℕ} (u₁ : Fin m₁ → ℝ) (u₂ : Fin m₂ → ℝ) (i : Fin m₁) :
    vecAppend u₁ u₂ (finSumFinEquiv (Sum.inl i)) = u₁ i := by
  simp [vecAppend]

lemma vecAppend_inr {m₁ m₂ : ℕ} (u₁ : Fin m₁ → ℝ) (u₂ : Fin m₂ → ℝ) (i : Fin m₂) :
    vecAppend u₁ u₂ (finSumFinEquiv (Sum.inr i)) = u₂ i := by
  simp [vecAppend]

lemma vecAppend_injective {m₁ m₂ : ℕ} :
    Function.Injective (fun p : (Fin m₁ → ℝ) × (Fin m₂ → ℝ) => vecAppend p.1 p.2) := by
  intro ⟨u₁, u₂⟩ ⟨v₁, v₂⟩ h
  ext i
  · have h1 := congrFun h (finSumFinEquiv (Sum.inl i))
    dsimp only at h1
    rw [vecAppend_inl, vecAppend_inl] at h1
    exact h1
  · have h2 := congrFun h (finSumFinEquiv (Sum.inr i))
    dsimp only at h2
    rw [vecAppend_inr, vecAppend_inr] at h2
    exact h2

lemma blockDiagMat_mulVec_vecAppend {m₁ m₂ : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin m₁) ℝ) (A₂ : Matrix (Fin m₂) (Fin m₂) ℝ)
    (v₁ : Fin m₁ → ℝ) (v₂ : Fin m₂ → ℝ) :
    (blockDiagMat A₁ A₂).mulVec (vecAppend v₁ v₂) =
      vecAppend (A₁.mulVec v₁) (A₂.mulVec v₂) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, blockDiagMat, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  rcases hi : finSumFinEquiv.symm i with i1 | i2
  · simp [vecAppend, hi, Matrix.fromBlocks, Matrix.mulVec, dotProduct]
  · simp [vecAppend, hi, Matrix.fromBlocks, Matrix.mulVec, dotProduct]

lemma unnormY_blockDiag {m₁ m₂ : ℕ}
    (B₁ : Matrix (Fin m₁) (Fin m₁) ℝ) (B₂ : Matrix (Fin m₂) (Fin m₂) ℝ)
    (u₁ : Fin m₁ → ℝ) (u₂ : Fin m₂ → ℝ) :
    unnormY (blockDiagMat B₁ B₂) (vecAppend u₁ u₂) =
      vecAppend (unnormY B₁ u₁) (unnormY B₂ u₂) := by
  have hexp : (fun k => Real.exp (vecAppend u₁ u₂ k)) =
      vecAppend (fun k => Real.exp (u₁ k)) (fun k => Real.exp (u₂ k)) := by
    ext k; unfold vecAppend; cases finSumFinEquiv.symm k <;> rfl
  ext j
  unfold unnormY
  rw [hexp, blockDiagMat_transpose, blockDiagMat_mulVec_vecAppend]
  unfold vecAppend
  cases finSumFinEquiv.symm j <;> rfl

lemma unnormF_blockDiag {m₁ m₂ : ℕ}
    (A₁ B₁ : Matrix (Fin m₁) (Fin m₁) ℝ) (A₂ B₂ : Matrix (Fin m₂) (Fin m₂) ℝ)
    (u₁ : Fin m₁ → ℝ) (u₂ : Fin m₂ → ℝ) :
    unnormF (blockDiagMat A₁ A₂) (blockDiagMat B₁ B₂) (vecAppend u₁ u₂) =
      vecAppend (unnormF A₁ B₁ u₁) (unnormF A₂ B₂ u₂) := by
  ext i
  unfold unnormF
  rw [unnormY_blockDiag, blockDiagMat_mulVec_vecAppend]
  unfold vecAppend
  cases finSumFinEquiv.symm i <;> rfl

lemma unnormDF_blockDiag {m₁ m₂ : ℕ}
    (A₁ B₁ : Matrix (Fin m₁) (Fin m₁) ℝ) (A₂ B₂ : Matrix (Fin m₂) (Fin m₂) ℝ)
    (u₁ : Fin m₁ → ℝ) (u₂ : Fin m₂ → ℝ) :
    unnormDF (blockDiagMat A₁ A₂) (blockDiagMat B₁ B₂) (vecAppend u₁ u₂) =
      blockDiagMat (unnormDF A₁ B₁ u₁) (unnormDF A₂ B₂ u₂) := by
  ext i k
  unfold unnormDF
  rw [unnormY_blockDiag]
  simp only [blockDiagMat, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  rcases hi : finSumFinEquiv.symm i with i1 | i2 <;>
  rcases hk : finSumFinEquiv.symm k with k1 | k2
  · have hik : (i = k) ↔ (i1 = k1) := by
      constructor
      · intro h; subst h; rw [hi] at hk; exact Sum.inl.inj hk
      · intro h; subst h; exact finSumFinEquiv.symm.injective (hi.trans hk.symm)
    simp [Matrix.fromBlocks, vecAppend, hk, hik]
  · have hne : i ≠ k := fun h => by subst h; rw [hi] at hk; exact Sum.inl_ne_inr hk
    simp [Matrix.fromBlocks, vecAppend, hk, hne]
  · have hne : i ≠ k := fun h => by subst h; rw [hi] at hk; exact Sum.inr_ne_inl hk
    simp [Matrix.fromBlocks, vecAppend, hk, hne]
  · have hik : (i = k) ↔ (i2 = k2) := by
      constructor
      · intro h; subst h; rw [hi] at hk; exact Sum.inr.inj hk
      · intro h; subst h; exact finSumFinEquiv.symm.injective (hi.trans hk.symm)
    simp [Matrix.fromBlocks, vecAppend, hk, hik]

/-- Direct-sum product lemma for regular unnormalized exponential fixed points. -/
theorem unnorm_blockDiag_mul {m₁ m₂ : ℕ}
    {A₁ B₁ : Matrix (Fin m₁) (Fin m₁) ℝ} {A₂ B₂ : Matrix (Fin m₂) (Fin m₂) ℝ}
    {S₁ : Finset (Fin m₁ → ℝ)} {S₂ : Finset (Fin m₂ → ℝ)}
    (h1 : ∀ u ∈ S₁, IsRegularUnnormFP A₁ B₁ u)
    (h2 : ∀ u ∈ S₂, IsRegularUnnormFP A₂ B₂ u) :
    ∃ S : Finset (Fin (m₁ + m₂) → ℝ),
      S.card = S₁.card * S₂.card ∧
      ∀ u ∈ S, IsRegularUnnormFP (blockDiagMat A₁ A₂) (blockDiagMat B₁ B₂) u := by
  let S := (S₁ ×ˢ S₂).image (fun p => vecAppend p.1 p.2)
  refine ⟨S, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ vecAppend_injective, Finset.card_product]
  · intro u hu
    obtain ⟨⟨u₁, u₂⟩, hp, rfl⟩ := Finset.mem_image.mp hu
    rcases Finset.mem_product.mp hp with ⟨hu₁, hu₂⟩
    have hr1 := h1 u₁ hu₁
    have hr2 := h2 u₂ hu₂
    refine ⟨?_, ?_⟩
    · rw [unnormF_blockDiag, hr1.1, hr2.1]
      ext i; unfold vecAppend; cases finSumFinEquiv.symm i <;> rfl
    · rw [unnormDF_blockDiag, blockDiagMat_det]
      exact mul_ne_zero hr1.2 hr2.2

/-- `k`-fold block-diagonal power `diag(A₀, ..., A₀)` of size `(b * k) × (b * k)`. -/
def blockPow {b : ℕ} (k : ℕ) (A₀ : Matrix (Fin b) (Fin b) ℝ) :
    Matrix (Fin (b * k)) (Fin (b * k)) ℝ :=
  match k with
  | 0 => 0
  | k + 1 => blockDiagMat (blockPow k A₀) A₀

lemma blockPow_transpose {b : ℕ} (k : ℕ) (A₀ : Matrix (Fin b) (Fin b) ℝ) :
    (blockPow k A₀)ᵀ = blockPow k A₀ᵀ := by
  induction k with
  | zero => ext i; exact Fin.elim0 i
  | succ k ih =>
    unfold blockPow
    rw [blockDiagMat_transpose, ih]

lemma blockPow_nonpos {b : ℕ} (k : ℕ) {A₀ : Matrix (Fin b) (Fin b) ℝ}
    (h0 : ∀ i j, A₀ i j ≤ 0) :
    ∀ i j, blockPow k A₀ i j ≤ 0 := by
  induction k with
  | zero => intro i; exact Fin.elim0 i
  | succ k ih =>
    exact blockDiagMat_nonpos ih h0

lemma unnorm_zero_reg :
    ∃ S : Finset (Fin 0 → ℝ), S.card = 1 ∧
      ∀ u ∈ S, IsRegularUnnormFP (0 : Matrix (Fin 0) (Fin 0) ℝ) 0 u := by
  refine ⟨{Fin.elim0}, rfl, ?_⟩
  intro u _
  refine ⟨by ext i; exact Fin.elim0 i, ?_⟩
  simp [Matrix.det_isEmpty]

/-- `k`-fold block-diagonal power multiplies regular unnormalized fixed points to `S₀.card ^ k`. -/
theorem unnorm_blockPow {b : ℕ} (k : ℕ) {A₀ B₀ : Matrix (Fin b) (Fin b) ℝ}
    {S₀ : Finset (Fin b → ℝ)} (h0 : ∀ u ∈ S₀, IsRegularUnnormFP A₀ B₀ u) :
    ∃ S : Finset (Fin (b * k) → ℝ),
      S.card = S₀.card ^ k ∧
      ∀ u ∈ S, IsRegularUnnormFP (blockPow k A₀) (blockPow k B₀) u := by
  induction k with
  | zero => simpa [blockPow] using unnorm_zero_reg
  | succ k ih =>
    obtain ⟨Sk, hSk_card, hSk⟩ := ih
    obtain ⟨S', hS'_card, hS'⟩ := unnorm_blockDiag_mul hSk h0
    refine ⟨S', ?_, hS'⟩
    rw [hS'_card, hSk_card, pow_succ]

/-! ### 2. Slack-Pinned Game Construction and Smooth `ε`-Deformation -/

/-- The `(N + 1) × (N + 1)` slack-pinned payoff matrix with slack action at `Fin.last N`.
    Preserves symmetry (`(slackGame A Z)ᵀ = slackGame Aᵀ Z`) and 1-round strict dominance
    whenever `Z > 1` and `A ≤ 0`. -/
noncomputable def slackGame {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (Z : ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Fin.lastCases
    (Fin.lastCases 0 (fun _ => -Real.log Z))
    (fun i => Fin.lastCases (-Real.log Z) (fun j => -2 * Real.log Z + Z * A i j))

lemma slackGame_last_last {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (Z : ℝ) :
    slackGame A Z (Fin.last N) (Fin.last N) = 0 := by
  simp [slackGame]

lemma slackGame_last_castSucc {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (Z : ℝ) (j : Fin N) :
    slackGame A Z (Fin.last N) j.castSucc = -Real.log Z := by
  simp [slackGame]

lemma slackGame_castSucc_last {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (Z : ℝ) (i : Fin N) :
    slackGame A Z i.castSucc (Fin.last N) = -Real.log Z := by
  simp [slackGame]

lemma slackGame_castSucc_castSucc {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (Z : ℝ) (i j : Fin N) :
    slackGame A Z i.castSucc j.castSucc = -2 * Real.log Z + Z * A i j := by
  simp [slackGame]

lemma slackGame_transpose {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (Z : ℝ) :
    (slackGame A Z)ᵀ = slackGame Aᵀ Z := by
  ext i j
  refine Fin.lastCases ?_ (fun i' => ?_) i <;>
  refine Fin.lastCases ?_ (fun j' => ?_) j <;>
  simp [slackGame_last_last, slackGame_last_castSucc, slackGame_castSucc_last,
        slackGame_castSucc_castSucc]

lemma slackGame_strictDomBoth {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℝ} {Z : ℝ}
    (hZ : 1 < Z) (hA : ∀ i j, A i j ≤ 0) (hB : ∀ i j, B i j ≤ 0) :
    StrictDomBoth (slackGame A Z) (slackGame B Z) (Fin.last N) (Fin.last N) := by
  have hlog : 0 < Real.log Z := Real.log_pos hZ
  have hZpos : 0 < Z := lt_trans zero_lt_one hZ
  constructor
  · intro i hi j
    refine Fin.lastCases (fun h => absurd rfl h) (fun i' _ => ?_) i hi
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · rw [slackGame_castSucc_last, slackGame_last_last]; linarith
    · rw [slackGame_castSucc_castSucc, slackGame_last_castSucc]
      have : Z * A i' j' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hZpos.le (hA i' j')
      linarith
  · intro j hj i
    refine Fin.lastCases (fun h => absurd rfl h) (fun j' _ => ?_) j hj
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · rw [slackGame_last_castSucc, slackGame_last_last]; linarith
    · rw [slackGame_castSucc_castSucc, slackGame_castSucc_last]
      have : Z * B i' j' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hZpos.le (hB i' j')
      linarith

/-! Smooth `ε`-deformation family for slack-pinned lifting (`ε = 1 / Z ≥ 0`). -/
section SlackDeformation

noncomputable def slackSx {N : ℕ} (ε : ℝ) (u : Fin N → ℝ) : ℝ :=
  1 + ε * ∑ i : Fin N, Real.exp (u i)

noncomputable def slackWy {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    (ε : ℝ) (u : Fin N → ℝ) (j : Fin N) : ℝ :=
  Real.exp (Bᵀ.mulVec (fun i => Real.exp (u i)) j / slackSx ε u)

noncomputable def slackSy {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    (ε : ℝ) (u : Fin N → ℝ) : ℝ :=
  1 + ε * ∑ j : Fin N, slackWy B ε u j

noncomputable def slackYtil {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    (ε : ℝ) (u : Fin N → ℝ) (j : Fin N) : ℝ :=
  slackWy B ε u j / slackSy B ε u

noncomputable def slackG {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ)
    (ε : ℝ) (u : Fin N → ℝ) : Fin N → ℝ :=
  fun i => u i - A.mulVec (slackYtil B ε u) i

/-- Exact partial derivative `∂(slackWy_j)/∂u_k`. -/
noncomputable def slackDWy {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    (ε : ℝ) (u : Fin N → ℝ) (j k : Fin N) : ℝ :=
  let sx := slackSx ε u
  let arg := Bᵀ.mulVec (fun i => Real.exp (u i)) j
  slackWy B ε u j * ((B k j * Real.exp (u k) * sx - arg * (ε * Real.exp (u k))) / sx ^ 2)

/-- Exact partial derivative matrix `D_u slackG(ε, u)`. -/
noncomputable def slackDG {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ)
    (ε : ℝ) (u : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i k =>
    let sy := slackSy B ε u
    let dsy := ε * ∑ l : Fin N, slackDWy B ε u l k
    (if i = k then (1 : ℝ) else 0) -
      ∑ j : Fin N, A i j * ((slackDWy B ε u j k * sy - slackWy B ε u j * dsy) / sy ^ 2)

private lemma slackSx_pos {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (u : Fin N → ℝ) :
    0 < slackSx ε u := by
  unfold slackSx
  have hsum : 0 ≤ ∑ i : Fin N, Real.exp (u i) := Finset.sum_nonneg fun i _ => (Real.exp_pos _).le
  linarith [mul_nonneg hε hsum]

private lemma slackSy_pos {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (u : Fin N → ℝ) : 0 < slackSy B ε u := by
  unfold slackSy slackWy
  have hsum : 0 ≤ ∑ j : Fin N, Real.exp (Bᵀ.mulVec (fun i => Real.exp (u i)) j / slackSx ε u) :=
    Finset.sum_nonneg fun j _ => (Real.exp_pos _).le
  linarith [mul_nonneg hε hsum]

private lemma slackG_zero {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) (u : Fin N → ℝ) :
    slackG A B 0 u = unnormF A B u := by
  ext i
  unfold slackG unnormF
  congr 1
  have hy : slackYtil B 0 u = unnormY B u := by
    ext j; simp [slackYtil, slackSy, slackWy, slackSx, unnormY]
  rw [hy]

private lemma slackDG_zero {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) (u : Fin N → ℝ) :
    slackDG A B 0 u = unnormDF A B u := by
  ext i k
  simp only [slackDG, slackDWy, slackSy, slackWy, slackSx, unnormDF, unnormY,
    zero_mul, add_zero, div_one, one_pow, mul_one]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Exact identity between `bimatrixF (slackGame A Z) (slackGame B Z) 1 (u - log Z)` and
    `slackG A B (1 / Z) u` for all `Z > 0`. -/
private lemma bimatrixF_slackGame_eq {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ)
    {Z : ℝ} (hZ : 0 < Z) (u : Fin N → ℝ) :
    bimatrixF (slackGame A Z) (slackGame B Z) 1 (fun i => u i - Real.log Z) =
      slackG A B (1 / Z) u := by
  set ε : ℝ := 1 / Z
  have hZ_ne : Z ≠ 0 := ne_of_gt hZ
  have hexp_neglog : Real.exp (-Real.log Z) = ε := by
    rw [Real.exp_neg, Real.exp_log hZ, ← one_div]
  let v : Fin N → ℝ := fun i => u i - Real.log Z
  -- Step 1: Compute p = bimatrixP v
  have hZsum_p : ∑ i : Fin (N + 1), Real.exp (liftLogit v i) = slackSx ε u := by
    rw [Fin.sum_univ_castSucc, liftLogit_last, Real.exp_zero, add_comm]
    unfold slackSx
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [liftLogit_castSucc]
    dsimp only [v]
    rw [sub_eq_add_neg, Real.exp_add, hexp_neglog, mul_comm]
  have hp_cast : ∀ i : Fin N, bimatrixP v i.castSucc = ε * Real.exp (u i) / slackSx ε u := by
    intro i
    unfold bimatrixP softmax
    rw [hZsum_p, liftLogit_castSucc]
    dsimp only [v]
    rw [sub_eq_add_neg, Real.exp_add, hexp_neglog, mul_comm]
  have hp_sum : ∑ i : Fin (N + 1), bimatrixP v i = 1 := softmax_sum_one _
  -- Step 2: Compute payoff difference for Player 2: (B(Z)ᵀ p)_j - (B(Z)ᵀ p)_last
  have hBTp_diff : ∀ j : Fin N,
      (slackGame B Z)ᵀ.mulVec (bimatrixP v) j.castSucc -
      (slackGame B Z)ᵀ.mulVec (bimatrixP v) (Fin.last N) =
      -Real.log Z + Bᵀ.mulVec (fun i => Real.exp (u i)) j / slackSx ε u := by
    intro j
    have hlast : (slackGame B Z)ᵀ.mulVec (bimatrixP v) (Fin.last N) =
        (-Real.log Z) * ∑ i : Fin N, bimatrixP v i.castSucc := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [Fin.sum_univ_castSucc, slackGame_last_last, zero_mul, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [slackGame_castSucc_last]
    have hcast : (slackGame B Z)ᵀ.mulVec (bimatrixP v) j.castSucc =
        (-Real.log Z) * bimatrixP v (Fin.last N) +
        (-2 * Real.log Z) * (∑ i : Fin N, bimatrixP v i.castSucc) +
        Z * ∑ i : Fin N, B i j * bimatrixP v i.castSucc := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [Fin.sum_univ_castSucc, slackGame_last_castSucc]
      have hsplit : ∑ i : Fin N, slackGame B Z i.castSucc j.castSucc * bimatrixP v i.castSucc =
          (-2 * Real.log Z) * (∑ i : Fin N, bimatrixP v i.castSucc) +
          Z * ∑ i : Fin N, B i j * bimatrixP v i.castSucc := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by rw [slackGame_castSucc_castSucc]; ring
      rw [hsplit]; ring
    have hsum_split : bimatrixP v (Fin.last N) + ∑ i : Fin N, bimatrixP v i.castSucc = 1 := by
      rw [add_comm, ← Fin.sum_univ_castSucc]; exact hp_sum
    have hZterm : Z * ∑ i : Fin N, B i j * bimatrixP v i.castSucc =
        Bᵀ.mulVec (fun i => Real.exp (u i)) j / slackSx ε u := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hp_cast i]
      dsimp only [ε]
      field_simp [hZ_ne]
    rw [hcast, hlast, hZterm]
    set sP := ∑ i : Fin N, bimatrixP v i.castSucc
    have hplast : bimatrixP v (Fin.last N) = 1 - sP := by linarith
    rw [hplast]; ring
  -- Step 3: Compute q = bimatrixQ (slackGame B Z) 1 v via shift invariance
  let wq : Fin (N + 1) → ℝ := (slackGame B Z)ᵀ.mulVec (bimatrixP v)
  have hq_shift : bimatrixQ (slackGame B Z) 1 v =
      softmax (fun j => wq j - wq (Fin.last N)) := by
    unfold bimatrixQ
    have h1 : (1 : ℝ) • wq = wq := one_smul ℝ wq
    rw [h1]
    have hs := softmax_shift_invariant wq (-wq (Fin.last N))
    simpa [sub_eq_add_neg] using hs.symm
  have hZsum_q : ∑ j : Fin (N + 1), Real.exp (wq j - wq (Fin.last N)) = slackSy B ε u := by
    rw [Fin.sum_univ_castSucc, sub_self, Real.exp_zero, add_comm]
    unfold slackSy slackWy
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [wq]
    rw [hBTp_diff j, Real.exp_add, hexp_neglog]
  have hq_cast : ∀ j : Fin N,
      bimatrixQ (slackGame B Z) 1 v j.castSucc = ε * slackYtil B ε u j := by
    intro j
    rw [hq_shift]
    unfold softmax slackYtil
    rw [hZsum_q]
    dsimp only [wq]
    rw [hBTp_diff j, Real.exp_add, hexp_neglog]
    unfold slackWy; ring
  have hq_sum : ∑ j : Fin (N + 1), bimatrixQ (slackGame B Z) 1 v j = 1 := softmax_sum_one _
  -- Step 4: Compute Player 1 payoff difference (A(Z) q)_r - (A(Z) q)_last
  ext r
  unfold bimatrixF slackG
  dsimp only
  set q := bimatrixQ (slackGame B Z) 1 v
  have hAlast : (slackGame A Z).mulVec q (Fin.last N) =
      (-Real.log Z) * ∑ j : Fin N, q j.castSucc := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Fin.sum_univ_castSucc, slackGame_last_last, zero_mul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [slackGame_last_castSucc]
  have hAcast : (slackGame A Z).mulVec q r.castSucc =
      (-Real.log Z) * q (Fin.last N) +
      (-2 * Real.log Z) * (∑ j : Fin N, q j.castSucc) +
      Z * ∑ j : Fin N, A r j * q j.castSucc := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Fin.sum_univ_castSucc, slackGame_castSucc_last]
    have hsplit : ∑ j : Fin N, slackGame A Z r.castSucc j.castSucc * q j.castSucc =
        (-2 * Real.log Z) * (∑ j : Fin N, q j.castSucc) +
        Z * ∑ j : Fin N, A r j * q j.castSucc := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by rw [slackGame_castSucc_castSucc]; ring
    rw [hsplit]; ring
  have hq_split : q (Fin.last N) + ∑ j : Fin N, q j.castSucc = 1 := by
    rw [add_comm, ← Fin.sum_univ_castSucc]; exact hq_sum
  have hAq_Z : Z * ∑ j : Fin N, A r j * q j.castSucc = A.mulVec (slackYtil B ε u) r := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hq_cast j]
    dsimp only [ε]
    field_simp [hZ_ne]
  rw [one_mul, hAcast, hAlast, hAq_Z]
  set sQ := ∑ j : Fin N, q j.castSucc
  have hqlast : q (Fin.last N) = 1 - sQ := by linarith
  rw [hqlast]; ring

/-- Exact partial derivative of `slackG A B ε` for all `ε ≥ 0`. -/
private lemma hasDerivAt_slackG {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (u : Fin N → ℝ) (i k : Fin N) :
    HasDerivAt (fun t => slackG A B ε (Function.update u k t) i)
      (slackDG A B ε u i k) (u k) := by
  have hupd_exp : ∀ l : Fin N,
      HasDerivAt (fun t => Real.exp (Function.update u k t l))
        (if l = k then Real.exp (u k) else 0) (u k) := by
    intro l
    by_cases hlk : l = k
    · subst hlk; simp only [Function.update_self, ↓reduceIte]; exact Real.hasDerivAt_exp (u l)
    · simp only [Function.update_of_ne hlk, hlk, ↓reduceIte]
      exact hasDerivAt_const (u k) (Real.exp (u l))
  have hsx_deriv : HasDerivAt (fun t => slackSx ε (Function.update u k t))
      (ε * Real.exp (u k)) (u k) := by
    have hsum : HasDerivAt (fun t => ∑ l : Fin N, Real.exp (Function.update u k t l))
        (∑ l : Fin N, if l = k then Real.exp (u k) else 0) (u k) :=
      HasDerivAt.fun_sum fun l _ => hupd_exp l
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
    exact (hsum.const_mul ε).const_add 1
  have hwy_deriv : ∀ j : Fin N,
      HasDerivAt (fun t => slackWy B ε (Function.update u k t) j)
        (slackDWy B ε u j k) (u k) := by
    intro j
    have hnum : HasDerivAt
        (fun t => Bᵀ.mulVec (fun l => Real.exp (Function.update u k t l)) j)
        (B k j * Real.exp (u k)) (u k) := by
      have hsum : HasDerivAt
          (fun t => ∑ l : Fin N, B l j * Real.exp (Function.update u k t l))
          (∑ l : Fin N, B l j * (if l = k then Real.exp (u k) else 0)) (u k) :=
        HasDerivAt.fun_sum fun l _ => (hupd_exp l).const_mul (B l j)
      have hval : (∑ l : Fin N, B l j * (if l = k then Real.exp (u k) else 0)) =
          B k j * Real.exp (u k) := by simp [mul_ite]
      rw [hval] at hsum
      exact hsum
    have hupd_eq : Function.update u k (u k) = u := Function.update_eq_self k u
    have hsx_ne : slackSx ε (Function.update u k (u k)) ≠ 0 := by
      rw [hupd_eq]; exact ne_of_gt (slackSx_pos hε u)
    have hdiv := hnum.fun_div hsx_deriv hsx_ne
    have hexp : HasDerivAt (fun t => slackWy B ε (Function.update u k t) j)
        (slackWy B ε (Function.update u k (u k)) j *
          ((B k j * Real.exp (u k) * slackSx ε (Function.update u k (u k)) -
            Bᵀ.mulVec (fun l => Real.exp (Function.update u k (u k) l)) j * (ε * Real.exp (u k))) /
            (slackSx ε (Function.update u k (u k))) ^ 2)) (u k) := hdiv.exp
    rw [hupd_eq] at hexp
    exact hexp
  have hsy_deriv : HasDerivAt (fun t => slackSy B ε (Function.update u k t))
      (ε * ∑ l : Fin N, slackDWy B ε u l k) (u k) := by
    have hsum : HasDerivAt (fun t => ∑ l : Fin N, slackWy B ε (Function.update u k t) l)
        (∑ l : Fin N, slackDWy B ε u l k) (u k) :=
      HasDerivAt.fun_sum fun l _ => hwy_deriv l
    exact (hsum.const_mul ε).const_add 1
  have hytil_deriv : ∀ j : Fin N,
      HasDerivAt (fun t => slackYtil B ε (Function.update u k t) j)
        ((slackDWy B ε u j k * slackSy B ε u -
          slackWy B ε u j * (ε * ∑ l : Fin N, slackDWy B ε u l k)) / (slackSy B ε u) ^ 2) (u k) := by
    intro j
    have hupd_eq : Function.update u k (u k) = u := Function.update_eq_self k u
    have hsy_ne : slackSy B ε (Function.update u k (u k)) ≠ 0 := by
      rw [hupd_eq]; exact ne_of_gt (slackSy_pos B hε u)
    have hdiv := (hwy_deriv j).fun_div hsy_deriv hsy_ne
    change HasDerivAt (fun t => slackYtil B ε (Function.update u k t) j) _ (u k)
    rw [hupd_eq] at hdiv
    exact hdiv
  have hAy : HasDerivAt
      (fun t => ∑ j : Fin N, A i j * slackYtil B ε (Function.update u k t) j)
      (∑ j : Fin N, A i j * ((slackDWy B ε u j k * slackSy B ε u -
        slackWy B ε u j * (ε * ∑ l : Fin N, slackDWy B ε u l k)) / (slackSy B ε u) ^ 2)) (u k) :=
    HasDerivAt.fun_sum fun j _ => (hytil_deriv j).const_mul (A i j)
  have hu : HasDerivAt (fun t => Function.update u k t i)
      (if i = k then (1 : ℝ) else 0) (u k) := by
    by_cases hik : i = k
    · subst hik; simpa [Function.update_self] using hasDerivAt_id' (u i)
    · simpa [hik, Function.update_of_ne hik] using hasDerivAt_const (u k) (u i)
  exact hu.fun_sub hAy

/-- Exact Jacobian equality at `ε = 1 / Z` via uniqueness of derivatives. -/
private lemma bimatrixDF_slackGame_eq {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ)
    {Z : ℝ} (hZ : 0 < Z) (u : Fin N → ℝ) :
    bimatrixDF (slackGame A Z) (slackGame B Z) 1 (fun i => u i - Real.log Z) =
      slackDG A B (1 / Z) u := by
  ext i k
  have hε : 0 ≤ 1 / Z := div_nonneg zero_le_one hZ.le
  have hd1 := hasDerivAt_slackG A B hε u i k
  have hshift : HasDerivAt (fun t => t - Real.log Z) 1 (u k) :=
    (hasDerivAt_id' (u k)).sub_const (Real.log Z)
  have hd2 := (hasDerivAt_bimatrixF (slackGame A Z) (slackGame B Z) 1
    (fun r => u r - Real.log Z) i k).comp (u k) hshift
  have hfun_eq : ((fun t => bimatrixF (slackGame A Z) (slackGame B Z) 1
      (Function.update (fun r => u r - Real.log Z) k t) i) ∘ (fun t => t - Real.log Z)) =
      (fun t => slackG A B (1 / Z) (Function.update u k t) i) := by
    ext t
    simp only [Function.comp_apply]
    have hupd : Function.update (fun r => u r - Real.log Z) k (t - Real.log Z) =
        fun r => Function.update u k t r - Real.log Z := by
      ext r; by_cases hrk : r = k <;> simp [hrk]
    rw [hupd, bimatrixF_slackGame_eq A B hZ]
  rw [hfun_eq, mul_one] at hd2
  exact hd2.unique hd1

/-! ### 3. Joint Continuity on `(Fin N → ℝ) × {ε : ℝ // 0 ≤ ε}` & Krawczyk Persistence -/

private lemma continuous_sumFin {X ι : Type*} [TopologicalSpace X] [DecidableEq ι]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    have heq : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_slackSx {N : ℕ} :
    Continuous (fun p : (Fin N → ℝ) × {ε : ℝ // 0 ≤ ε} => slackSx p.2.1 p.1) := by
  unfold slackSx
  refine continuous_const.add (continuous_subtype_val.comp continuous_snd |>.mul ?_)
  exact continuous_sumFin Finset.univ _ fun i _ =>
    Real.continuous_exp.comp ((continuous_apply i).comp continuous_fst)

private lemma continuous_slackWy {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) (j : Fin N) :
    Continuous (fun p : (Fin N → ℝ) × {ε : ℝ // 0 ≤ ε} => slackWy B p.2.1 p.1 j) := by
  unfold slackWy
  apply Real.continuous_exp.comp
  refine Continuous.div ?_ continuous_slackSx (fun p => ne_of_gt (slackSx_pos p.2.2 p.1))
  exact continuous_sumFin Finset.univ _ fun i _ =>
    continuous_const.mul (Real.continuous_exp.comp ((continuous_apply i).comp continuous_fst))

private lemma continuous_slackSy {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) :
    Continuous (fun p : (Fin N → ℝ) × {ε : ℝ // 0 ≤ ε} => slackSy B p.2.1 p.1) := by
  unfold slackSy
  refine continuous_const.add (continuous_subtype_val.comp continuous_snd |>.mul ?_)
  exact continuous_sumFin Finset.univ _ fun j _ => continuous_slackWy B j

private lemma continuous_slackG {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    Continuous (fun p : (Fin N → ℝ) × {ε : ℝ // 0 ≤ ε} => slackG A B p.2.1 p.1 i) := by
  unfold slackG slackYtil
  refine ((continuous_apply i).comp continuous_fst).sub ?_
  exact continuous_sumFin Finset.univ _ fun j _ =>
    continuous_const.mul ((continuous_slackWy B j).div (continuous_slackSy B)
      (fun p => ne_of_gt (slackSy_pos B p.2.2 p.1)))

private lemma continuous_slackG_eps {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ)
    (u₀ : Fin N → ℝ) (i : Fin N) :
    Continuous (fun e : {ε : ℝ // 0 ≤ ε} => slackG A B e.1 u₀ i) := by
  have hsx : Continuous (fun e : {ε : ℝ // 0 ≤ ε} => slackSx e.1 u₀) :=
    continuous_const.add (continuous_subtype_val.mul continuous_const)
  have hwy : ∀ j : Fin N, Continuous (fun e : {ε : ℝ // 0 ≤ ε} => slackWy B e.1 u₀ j) := fun j =>
    Real.continuous_exp.comp
      (continuous_const.div hsx fun e => ne_of_gt (slackSx_pos e.2 u₀))
  have hsy : Continuous (fun e : {ε : ℝ // 0 ≤ ε} => slackSy B e.1 u₀) :=
    continuous_const.add (continuous_subtype_val.mul
      (continuous_sumFin (Finset.univ : Finset (Fin N))
        (fun j (e : {ε : ℝ // 0 ≤ ε}) => slackWy B e.1 u₀ j) fun j _ => hwy j))
  unfold slackG slackYtil
  apply Continuous.sub continuous_const
  apply continuous_sumFin (Finset.univ : Finset (Fin N))
    (fun j (e : {ε : ℝ // 0 ≤ ε}) => A i j * (slackWy B e.1 u₀ j / slackSy B e.1 u₀))
  intro j _
  exact continuous_const.mul ((hwy j).div hsy fun e => ne_of_gt (slackSy_pos B e.2 u₀))

private lemma continuous_slackDWy {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) (j k : Fin N) :
    Continuous (fun p : (Fin N → ℝ) × {ε : ℝ // 0 ≤ ε} => slackDWy B p.2.1 p.1 j k) := by
  unfold slackDWy
  refine (continuous_slackWy B j).mul (Continuous.div ?_ (continuous_slackSx.pow 2)
    (fun p => ne_of_gt (pow_pos (slackSx_pos p.2.2 p.1) 2)))
  have hexpk : Continuous (fun p : (Fin N → ℝ) × {ε : ℝ // 0 ≤ ε} => Real.exp (p.1 k)) :=
    Real.continuous_exp.comp ((continuous_apply k).comp continuous_fst)
  have harg : Continuous (fun p : (Fin N → ℝ) × {ε : ℝ // 0 ≤ ε} =>
      Bᵀ.mulVec (fun i => Real.exp (p.1 i)) j) :=
    continuous_sumFin Finset.univ _ fun i _ =>
      continuous_const.mul (Real.continuous_exp.comp ((continuous_apply i).comp continuous_fst))
  exact ((continuous_const.mul hexpk).mul continuous_slackSx).sub
    (harg.mul ((continuous_subtype_val.comp continuous_snd).mul hexpk))

private lemma continuous_slackDG {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) (i k : Fin N) :
    Continuous (fun p : (Fin N → ℝ) × {ε : ℝ // 0 ≤ ε} => slackDG A B p.2.1 p.1 i k) := by
  unfold slackDG
  apply Continuous.sub continuous_const
  apply continuous_sumFin (Finset.univ : Finset (Fin N))
    (fun j (p : (Fin N → ℝ) × {ε : ℝ // 0 ≤ ε}) =>
      A i j * ((slackDWy B p.2.1 p.1 j k * slackSy B p.2.1 p.1 -
        slackWy B p.2.1 p.1 j * (p.2.1 * ∑ l : Fin N, slackDWy B p.2.1 p.1 l k)) /
        (slackSy B p.2.1 p.1) ^ 2))
  intro j _
  have hdsy : Continuous (fun p : (Fin N → ℝ) × {ε : ℝ // 0 ≤ ε} =>
      p.2.1 * ∑ l : Fin N, slackDWy B p.2.1 p.1 l k) :=
    (continuous_subtype_val.comp continuous_snd).mul
      (continuous_sumFin (Finset.univ : Finset (Fin N))
        (fun l (p : (Fin N → ℝ) × {ε : ℝ // 0 ≤ ε}) => slackDWy B p.2.1 p.1 l k)
        fun l _ => continuous_slackDWy B l k)
  exact continuous_const.mul (Continuous.div
    (((continuous_slackDWy B j k).mul (continuous_slackSy B)).sub
      ((continuous_slackWy B j).mul hdsy))
    ((continuous_slackSy B).pow 2)
    (fun p => ne_of_gt (pow_pos (slackSy_pos B p.2.2 p.1) 2)))

/-- Helper: given any `R` with `R * unnormDF A B u₀ = 1`, Krawczyk persists `u₀` for small `ε > 0`. -/
private lemma slack_pin_single_point_aux {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ)
    (u₀ : Fin N → ℝ) (hF₀ : unnormF A B u₀ = 0)
    (R : Matrix (Fin N) (Fin N) ℝ) (hRJ₀ : R * unnormDF A B u₀ = 1)
    {δ_max : ℝ} (hδ_max : 0 < δ_max) :
    ∃ δ > 0, δ ≤ δ_max ∧ ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ u ∈ closedBox u₀ δ, slackG A B ε u = 0 ∧ (slackDG A B ε u).det ≠ 0 := by
  set η : ℝ := 1 / (2 * ((N : ℝ) + 1))
  have hη_pos : 0 < η := by positivity
  -- 1. Continuity of (u, ε) ↦ ∑ i, ∑ j, |(1 - R * slackDG A B ε u) i j| at (u₀, 0)
  let errSum : (Fin N → ℝ) × {ε : ℝ // 0 ≤ ε} → ℝ :=
    fun p => ∑ i : Fin N, ∑ j : Fin N, |(1 - R * slackDG A B p.2.1 p.1) i j|
  have herr_cont : Continuous errSum := by
    apply continuous_sumFin (Finset.univ : Finset (Fin N))
      (fun i (p : (Fin N → ℝ) × {ε : ℝ // 0 ≤ ε}) =>
        ∑ j : Fin N, |(1 - R * slackDG A B p.2.1 p.1) i j|)
    intro i _
    apply continuous_sumFin (Finset.univ : Finset (Fin N))
      (fun j (p : (Fin N → ℝ) × {ε : ℝ // 0 ≤ ε}) =>
        |(1 - R * slackDG A B p.2.1 p.1) i j|)
    intro j _
    apply Continuous.abs
    simp only [Matrix.sub_apply, Matrix.mul_apply]
    apply Continuous.sub continuous_const
    apply continuous_sumFin (Finset.univ : Finset (Fin N))
      (fun s (p : (Fin N → ℝ) × {ε : ℝ // 0 ≤ ε}) => R i s * slackDG A B p.2.1 p.1 s j)
    intro s _
    exact continuous_const.mul (continuous_slackDG A B s j)
  have herr_zero : errSum (u₀, ⟨0, le_rfl⟩) = 0 := by
    dsimp only [errSum]
    rw [slackDG_zero, hRJ₀, sub_self]
    simp
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp herr_cont.continuousAt η hη_pos
  let δ : ℝ := min δ_max (ρ / 2)
  have hδ_pos : 0 < δ := lt_min hδ_max (half_pos hρ_pos)
  have hδ_le_max : δ ≤ δ_max := min_le_left _ _
  have hδ_lt_ρ : δ < ρ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hρ_pos)
  let ε₁ : ℝ := ρ / 2
  have hε₁_pos : 0 < ε₁ := half_pos hρ_pos
  -- 2. Continuity of ε ↦ ∑ i, |(R *ᵥ slackG A B ε u₀) i| at ε = 0
  let resSum : {ε : ℝ // 0 ≤ ε} → ℝ :=
    fun e => ∑ i : Fin N, |(R.mulVec (slackG A B e.1 u₀)) i|
  have hres_cont : Continuous resSum := by
    apply continuous_sumFin (Finset.univ : Finset (Fin N))
      (fun i (e : {ε : ℝ // 0 ≤ ε}) => |(R.mulVec (slackG A B e.1 u₀)) i|)
    intro i _
    apply Continuous.abs
    simp only [Matrix.mulVec, dotProduct]
    apply continuous_sumFin (Finset.univ : Finset (Fin N))
      (fun s (e : {ε : ℝ // 0 ≤ ε}) => R i s * slackG A B e.1 u₀ s)
    intro s _
    exact continuous_const.mul (continuous_slackG_eps A B u₀ s)
  have hres_zero : resSum ⟨0, le_rfl⟩ = 0 := by
    dsimp only [resSum]
    rw [slackG_zero, hF₀, Matrix.mulVec_zero]
    simp
  obtain ⟨ρ₂, hρ₂_pos, hρ₂⟩ := Metric.continuousAt_iff.mp hres_cont.continuousAt (δ / 2) (half_pos hδ_pos)
  let ε₀ : ℝ := min ε₁ (ρ₂ / 2)
  have hε₀_pos : 0 < ε₀ := lt_min hε₁_pos (half_pos hρ₂_pos)
  refine ⟨δ, hδ_pos, hδ_le_max, ε₀, hε₀_pos, fun ε hε_pos hε_le => ?_⟩
  let e : {ε : ℝ // 0 ≤ ε} := ⟨ε, hε_pos.le⟩
  have he_lt_ρ₂ : dist e ⟨0, le_rfl⟩ < ρ₂ := by
    change |ε - 0| < ρ₂
    rw [sub_zero, abs_of_pos hε_pos]
    exact lt_of_le_of_lt (le_trans hε_le (min_le_right _ _)) (half_lt_self hρ₂_pos)
  have hself : ∀ i : Fin N, |(R.mulVec (slackG A B ε u₀)) i| ≤ δ / 2 := by
    have hlt := hρ₂ he_lt_ρ₂
    rw [hres_zero, Real.dist_eq, sub_zero] at hlt
    have hnn : 0 ≤ resSum e := Finset.sum_nonneg fun k _ => abs_nonneg _
    rw [abs_of_nonneg hnn] at hlt
    intro i
    have hle : |(R.mulVec (slackG A B ε u₀)) i| ≤ resSum e :=
      Finset.single_le_sum (f := fun k : Fin N => |(R.mulVec (slackG A B ε u₀)) k|)
        (fun k _ => abs_nonneg _) (Finset.mem_univ i)
    linarith
  have hM : ∀ w ∈ closedBox u₀ δ, ∀ i j : Fin N,
      |(1 - R * slackDG A B ε w) i j| ≤ η := by
    intro w hw i j
    have hdist_w : dist w u₀ < ρ :=
      lt_of_le_of_lt (dist_le_of_coord w u₀ hδ_pos.le hw) hδ_lt_ρ
    have hdist_e : dist e ⟨0, le_rfl⟩ < ρ := by
      change |ε - 0| < ρ
      rw [sub_zero, abs_of_pos hε_pos]
      exact lt_of_le_of_lt (le_trans hε_le (min_le_left _ _)) (half_lt_self hρ_pos)
    have hdist_prod : dist (w, e) (u₀, (⟨0, le_rfl⟩ : {ε : ℝ // 0 ≤ ε})) < ρ := by
      rw [Prod.dist_eq]; exact max_lt hdist_w hdist_e
    have hlt := hρ hdist_prod
    rw [herr_zero, Real.dist_eq, sub_zero] at hlt
    have hnn : 0 ≤ errSum (w, e) :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _
    rw [abs_of_nonneg hnn] at hlt
    have hle1 : |(1 - R * slackDG A B ε w) i j| ≤
        ∑ b : Fin N, |(1 - R * slackDG A B ε w) i b| :=
      Finset.single_le_sum (f := fun b : Fin N => |(1 - R * slackDG A B ε w) i b|)
        (fun b _ => abs_nonneg _) (Finset.mem_univ j)
    have hle2 : ∑ b : Fin N, |(1 - R * slackDG A B ε w) i b| ≤ errSum (w, e) :=
      Finset.single_le_sum (f := fun a : Fin N => ∑ b : Fin N, |(1 - R * slackDG A B ε w) a b|)
        (fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _) (Finset.mem_univ i)
    linarith
  have hrow : ∀ i : Fin N, ∑ _j : Fin N, η ≤ (1 : ℝ) / 2 := by
    intro i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, η]
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  exact krawczyk_exists_regular_zero (slackG A B ε) (slackDG A B ε) u₀ δ hδ_pos R
    (fun _ _ => η) (fun w _ i j => hasDerivAt_slackG A B hε_pos.le w i j) hself hM hrow

private lemma slack_pin_single_point {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ)
    (u₀ : Fin N → ℝ) (hreg : IsRegularUnnormFP A B u₀)
    {δ_max : ℝ} (hδ_max : 0 < δ_max) :
    ∃ δ > 0, δ ≤ δ_max ∧ ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ u ∈ closedBox u₀ δ, slackG A B ε u = 0 ∧ (slackDG A B ε u).det ≠ 0 :=
  slack_pin_single_point_aux A B u₀ hreg.1 (unnormDF A B u₀)⁻¹
    (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hreg.2)) hδ_max

/-- **Theorem 3.1 (Slack-Pinned Lifting Theorem).**
    Given ANY `N × N` bimatrix `(A, B)` and ANY finite set `U` of regular unnormalized
    exponential fixed points, there exists `Z₀ > 1` such that for EVERY `Z ≥ Z₀`,
    the `(N + 1) × (N + 1)` slack-pinned game `(slackGame A Z, slackGame B Z)` at `λ = 1`
    admits at least `U.card` pairwise distinct strictly regular Logit QREs! -/
theorem slack_pin_lift_regular {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ)
    (U : Finset (Fin N → ℝ)) (hU : ∀ u ∈ U, IsRegularUnnormFP A B u) :
    ∃ Z₀ > (1 : ℝ), ∀ Z : ℝ, Z₀ ≤ Z →
      ∃ S : Finset ((Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)),
        S.card = U.card ∧
        ∀ pq ∈ S, IsRegularLogitQRE (slackGame A Z) (slackGame B Z) 1 pq.1 pq.2 := by
  let pairs := (U ×ˢ U).filter (fun p => p.1 ≠ p.2)
  have hsep : ∃ δ_max > 0, ∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ ≠ u₂ → 2 * δ_max < dist u₁ u₂ := by
    by_cases hp : pairs.Nonempty
    · set dmin := (pairs.image fun p => dist p.1 p.2).min' (hp.image _)
      have hdmin_pos : 0 < dmin := by
        have hmem := Finset.min'_mem (pairs.image fun p => dist p.1 p.2) (hp.image _)
        obtain ⟨⟨u₁, u₂⟩, hp', heq⟩ := Finset.mem_image.mp hmem
        have : dmin = dist u₁ u₂ := heq.symm
        rw [this]
        exact dist_pos.mpr (Finset.mem_filter.mp hp').2
      refine ⟨dmin / 3, by linarith, fun u₁ hu₁ u₂ hu₂ hne => ?_⟩
      have hmem : dist u₁ u₂ ∈ pairs.image (fun p => dist p.1 p.2) :=
        Finset.mem_image.mpr ⟨(u₁, u₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu₁, hu₂⟩, hne⟩, rfl⟩
      have hle : dmin ≤ dist u₁ u₂ := Finset.min'_le _ _ hmem
      linarith
    · refine ⟨1, zero_lt_one, fun u₁ hu₁ u₂ hu₂ hne => ?_⟩
      exfalso
      exact hp ⟨(u₁, u₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu₁, hu₂⟩, hne⟩⟩
  obtain ⟨δ_max, hδ_max_pos, hsep_lt⟩ := hsep
  have hpt : ∀ u ∈ U, ∃ δ > 0, δ ≤ δ_max ∧ ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ u' ∈ closedBox u δ, slackG A B ε u' = 0 ∧ (slackDG A B ε u').det ≠ 0 :=
    fun u hu => slack_pin_single_point A B u (hU u hu) hδ_max_pos
  have hunif : ∃ εStar > 0, ∀ u ∈ U, ∀ ε : ℝ, 0 < ε → ε ≤ εStar →
      ∃ u' ∈ closedBox u δ_max, slackG A B ε u' = 0 ∧ (slackDG A B ε u').det ≠ 0 := by
    induction U using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert a s ha ih =>
      have ha_reg : a ∈ insert a s := Finset.mem_insert_self a s
      obtain ⟨δa, _, hδa_le, εa, hεa_pos, hfa⟩ := hpt a ha_reg
      obtain ⟨εs, hεs_pos, hfs⟩ := ih
        (fun u hu => hU u (Finset.mem_insert_of_mem hu))
        (fun u₁ hu₁ u₂ hu₂ => hsep_lt u₁ (Finset.mem_insert_of_mem hu₁) u₂ (Finset.mem_insert_of_mem hu₂))
        (fun u hu => hpt u (Finset.mem_insert_of_mem hu))
      refine ⟨min εa εs, lt_min hεa_pos hεs_pos, fun u hu ε hε_pos hε_le => ?_⟩
      rcases Finset.mem_insert.mp hu with rfl | hus
      · obtain ⟨u', hu'_box, hu'_G, hu'_DG⟩ := hfa ε hε_pos (le_trans hε_le (min_le_left _ _))
        exact ⟨u', fun r => le_trans (hu'_box r) hδa_le, hu'_G, hu'_DG⟩
      · exact hfs u hus ε hε_pos (le_trans hε_le (min_le_right _ _))
  obtain ⟨εStar, hεStar_pos, hlift⟩ := hunif
  refine ⟨max 2 (1 / εStar + 1), lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun Z hZ => ?_⟩
  have hZ_gt1 : 1 < Z := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hZ)
  have hZ_pos : 0 < Z := lt_trans zero_lt_one hZ_gt1
  have hε_pos : 0 < 1 / Z := div_pos zero_lt_one hZ_pos
  have hε_le : 1 / Z ≤ εStar := by
    have hZ_ge : 1 / εStar ≤ Z := by linarith [le_trans (le_max_right 2 (1 / εStar + 1)) hZ]
    have h1 : 1 ≤ Z * εStar := by
      have := (div_le_iff₀ hεStar_pos).mp hZ_ge
      linarith
    exact (div_le_iff₀ hZ_pos).mpr (by linarith)
  let chooseU : (Fin N → ℝ) → (Fin N → ℝ) := fun u =>
    if h : u ∈ U then (hlift u h (1 / Z) hε_pos hε_le).choose else u
  have hchoose_spec : ∀ u ∈ U,
      chooseU u ∈ closedBox u δ_max ∧
      slackG A B (1 / Z) (chooseU u) = 0 ∧
      (slackDG A B (1 / Z) (chooseU u)).det ≠ 0 := by
    intro u hu
    simp only [chooseU, hu, ↓reduceDIte]
    exact (hlift u hu (1 / Z) hε_pos hε_le).choose_spec
  let embed : (Fin N → ℝ) → (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) :=
    fun u =>
      let v := fun i => chooseU u i - Real.log Z
      (bimatrixP v, bimatrixQ (slackGame B Z) 1 v)
  have hinj : Set.InjOn embed ↑U := by
    intro u₁ hu₁ u₂ hu₂ heq
    have hp_eq : bimatrixP (fun i => chooseU u₁ i - Real.log Z) =
        bimatrixP (fun i => chooseU u₂ i - Real.log Z) := congrArg Prod.fst heq
    have hv_eq := bimatrixP_injective hp_eq
    have hcu_eq : chooseU u₁ = chooseU u₂ := by
      ext i; have := congrFun hv_eq i; linarith
    by_contra hne
    have h1 := (hchoose_spec u₁ hu₁).1
    have h2 := (hchoose_spec u₂ hu₂).1
    have hd1 : dist (chooseU u₁) u₁ ≤ δ_max := dist_le_of_coord _ _ hδ_max_pos.le h1
    have hd2 : dist (chooseU u₂) u₂ ≤ δ_max := dist_le_of_coord _ _ hδ_max_pos.le h2
    rw [hcu_eq] at hd1
    have htri : dist u₁ u₂ ≤ dist u₁ (chooseU u₂) + dist (chooseU u₂) u₂ := dist_triangle _ _ _
    rw [dist_comm u₁ (chooseU u₂)] at htri
    have hgt := hsep_lt u₁ hu₁ u₂ hu₂ hne
    linarith
  refine ⟨U.image embed, Finset.card_image_of_injOn hinj, fun pq hpq => ?_⟩
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hpq
  have hspec := hchoose_spec u hu
  have hF0 : bimatrixF (slackGame A Z) (slackGame B Z) 1
      (fun i => chooseU u i - Real.log Z) = 0 := by
    rw [bimatrixF_slackGame_eq A B hZ_pos, hspec.2.1]
  have hDF0 : (bimatrixDF (slackGame A Z) (slackGame B Z) 1
      (fun i => chooseU u i - Real.log Z)).det ≠ 0 := by
    rw [bimatrixDF_slackGame_eq A B hZ_pos]; exact hspec.2.2
  exact bimatrix_zero_to_regular_qre (slackGame A Z) (slackGame B Z) 1 _ hF0 hDF0

/-- Combined block-diagonal matrices for an arbitrary list of `(b_r, A_r, B_r, S_r)` blocks. -/
noncomputable def blockSpecMat :
    (L : List (Σ b : ℕ, Matrix (Fin b) (Fin b) ℝ × Matrix (Fin b) (Fin b) ℝ × ℕ)) →
    Matrix (Fin (L.map Sigma.fst).sum) (Fin (L.map Sigma.fst).sum) ℝ ×
    Matrix (Fin (L.map Sigma.fst).sum) (Fin (L.map Sigma.fst).sum) ℝ
  | [] => (0, 0)
  | ⟨_, A₁, B₁, _⟩ :: rest =>
      let (Ar, Br) := blockSpecMat rest
      (blockDiagMat A₁ Ar, blockDiagMat B₁ Br)

/-- **General `k`-Block Slack-Pinned Block-Multiplicative Lifting Theorem.**
    Given any list of `b_r × b_r` blocks `(A_r, B_r)` with `S_r` regular unnormalized fixed points,
    appending 1 slack action produces an `(N + 1) × (N + 1)` game (`N = ∑ b_r`) admitting at least
    `∏ S_r` pairwise distinct strictly regular Logit QREs at `λ = 1`. -/
theorem slack_block_lift_regular
    (L : List (Σ b : ℕ, Matrix (Fin b) (Fin b) ℝ × Matrix (Fin b) (Fin b) ℝ × ℕ))
    (hL : ∀ blk ∈ L, ∃ S : Finset (Fin blk.1 → ℝ),
      S.card = blk.2.2.2 ∧ ∀ u ∈ S, IsRegularUnnormFP blk.2.1 blk.2.2.1 u) :
    let N := (L.map Sigma.fst).sum
    let AB := blockSpecMat L
    ∃ Z₀ > (1 : ℝ), ∀ Z : ℝ, Z₀ ≤ Z →
      ∃ S : Finset ((Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)),
        S.card = (L.map fun blk => blk.2.2.2).prod ∧
        ∀ pq ∈ S, IsRegularLogitQRE (slackGame AB.1 Z) (slackGame AB.2 Z) 1 pq.1 pq.2 := by
  have hprod : ∀ (L' : List (Σ b : ℕ, Matrix (Fin b) (Fin b) ℝ × Matrix (Fin b) (Fin b) ℝ × ℕ)),
      (∀ blk ∈ L', ∃ S : Finset (Fin blk.1 → ℝ),
        S.card = blk.2.2.2 ∧ ∀ u ∈ S, IsRegularUnnormFP blk.2.1 blk.2.2.1 u) →
      ∃ U : Finset (Fin (L'.map Sigma.fst).sum → ℝ),
        U.card = (L'.map fun blk => blk.2.2.2).prod ∧
        ∀ u ∈ U, IsRegularUnnormFP (blockSpecMat L').1 (blockSpecMat L').2 u := by
    intro L'
    induction L' with
    | nil =>
      intro _
      exact unnorm_zero_reg
    | cons blk rest ih =>
      rcases blk with ⟨b, A₁, B₁, s₁⟩
      intro hcons
      obtain ⟨S1, hS1_card, hS1⟩ := hcons ⟨b, A₁, B₁, s₁⟩ List.mem_cons_self
      obtain ⟨Sr, hSr_card, hSr⟩ := ih fun x hx => hcons x (List.mem_cons_of_mem _ hx)
      obtain ⟨U, hU_card, hU⟩ := unnorm_blockDiag_mul hS1 hSr
      refine ⟨U, ?_, hU⟩
      exact hU_card.trans (by rw [hS1_card, hSr_card]; rfl)
  obtain ⟨U, hU_card, hU⟩ := hprod L hL
  obtain ⟨Z₀, hZ₀, hlift⟩ := slack_pin_lift_regular (blockSpecMat L).1 (blockSpecMat L).2 U hU
  refine ⟨Z₀, hZ₀, fun Z hZ => ?_⟩
  obtain ⟨S, hS_card, hS⟩ := hlift Z hZ
  exact ⟨S, hS_card.trans hU_card, hS⟩

/-! ### 4. Unconditional Super-`3^n` Asymptotic Theorems -/

/-- **Unconditional Super-`3^n` Theorem (`3k + 1` Family):**
    For EVERY `k : ℕ`, there exists a symmetric `(3 * k + 1) × (3 * k + 1)` potential game
    (`A = Aᵀ`) admitting at least `39 ^ k` pairwise distinct strictly regular Logit QREs at `λ = 1`. -/
theorem mu_qre_super_3pow_n (k : ℕ) :
    ∃ (A : Matrix (Fin (3 * k + 1)) (Fin (3 * k + 1)) ℝ),
      Aᵀ = A ∧
      ∃ S : Finset ((Fin (3 * k + 1) → ℝ) × (Fin (3 * k + 1) → ℝ)),
        S.card = 39 ^ k ∧ ∀ pq ∈ S, IsRegularLogitQRE A A 1 pq.1 pq.2 := by
  obtain ⟨S3, hS3_card, hS3⟩ := cert_block3_S39
  obtain ⟨U, hU_card, hU⟩ := unnorm_blockPow k hS3
  obtain ⟨Z₀, _, hlift⟩ := slack_pin_lift_regular (blockPow k block3Mat) (blockPow k block3Mat) U hU
  obtain ⟨S, hS_card, hS⟩ := hlift Z₀ le_rfl
  refine ⟨slackGame (blockPow k block3Mat) Z₀, ?_, S, ?_, hS⟩
  · rw [slackGame_transpose, blockPow_transpose, block3Mat_transpose]
  · rw [hS_card, hU_card, hS3_card]

private lemma super_3n_mod (k r : ℕ) (hr : r < 3) :
    ∃ (A : Matrix (Fin (3 * k + r + 1)) (Fin (3 * k + r + 1)) ℝ),
      Aᵀ = A ∧
      ∃ S : Finset ((Fin (3 * k + r + 1) → ℝ) × (Fin (3 * k + r + 1) → ℝ)),
        S.card = (if r = 0 then 1 else if r = 1 then 3 else 11) * 39 ^ k ∧
        ∀ pq ∈ S, IsRegularLogitQRE A A 1 pq.1 pq.2 := by
  obtain ⟨S3, hS3_card, hS3⟩ := cert_block3_S39
  obtain ⟨Uk, hUk_card, hUk⟩ := unnorm_blockPow k hS3
  have hUk_sym : (blockPow k block3Mat)ᵀ = blockPow k block3Mat := by
    rw [blockPow_transpose, block3Mat_transpose]
  interval_cases r
  · obtain ⟨Z₀, _, hlift⟩ := slack_pin_lift_regular (blockPow k block3Mat) (blockPow k block3Mat) Uk hUk
    obtain ⟨S, hS_card, hS⟩ := hlift Z₀ le_rfl
    refine ⟨slackGame (blockPow k block3Mat) Z₀, ?_, S, ?_, hS⟩
    · rw [slackGame_transpose, hUk_sym]
    · simp [hS_card, hUk_card, hS3_card]
  · obtain ⟨S1, hS1_card, hS1⟩ := cert_block1_S3
    obtain ⟨U, hU_card, hU⟩ := unnorm_blockDiag_mul hUk hS1
    let M := blockDiagMat (blockPow k block3Mat) block1Mat
    obtain ⟨Z₀, _, hlift⟩ := slack_pin_lift_regular M M U hU
    obtain ⟨S, hS_card, hS⟩ := hlift Z₀ le_rfl
    refine ⟨slackGame M Z₀, ?_, S, ?_, hS⟩
    · rw [slackGame_transpose]; dsimp only [M]; rw [blockDiagMat_transpose, hUk_sym, block1Mat_transpose]
    · simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
      rw [hS_card, hU_card, hUk_card, hS3_card, hS1_card]; ring
  · obtain ⟨S2, hS2_card, hS2⟩ := cert_block2_S11
    obtain ⟨U, hU_card, hU⟩ := unnorm_blockDiag_mul hUk hS2
    let M := blockDiagMat (blockPow k block3Mat) block2Mat
    obtain ⟨Z₀, _, hlift⟩ := slack_pin_lift_regular M M U hU
    obtain ⟨S, hS_card, hS⟩ := hlift Z₀ le_rfl
    refine ⟨slackGame M Z₀, ?_, S, ?_, hS⟩
    · rw [slackGame_transpose]; dsimp only [M]; rw [blockDiagMat_transpose, hUk_sym, block2Mat_transpose]
    · simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
      rw [hS_card, hU_card, hUk_card, hS3_card, hS2_card]; ring

/-- Padding `k` copies of `b = 3` (`S = 39`) by `b = 1` (`S = 3`) or `b = 2` (`S = 11`)
    gives a symmetric `n × n` potential game for EVERY `n ≥ 2` with `c_r * 39^k` regular QREs. -/
theorem super_3n_all_n (n : ℕ) (hn : 2 ≤ n) :
    let k := (n - 1) / 3
    let r := (n - 1) % 3
    let lb := (if r = 0 then 1 else if r = 1 then 3 else 11) * 39 ^ k
    ∃ (A : Matrix (Fin n) (Fin n) ℝ),
      Aᵀ = A ∧
      ∃ S : Finset ((Fin n → ℝ) × (Fin n → ℝ)),
        S.card = lb ∧ ∀ pq ∈ S, IsRegularLogitQRE A A 1 pq.1 pq.2 := by
  dsimp only
  have hr : (n - 1) % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hdiv : 3 * ((n - 1) / 3) + (n - 1) % 3 + 1 = n := by
    have h := Nat.div_add_mod (n - 1) 3
    omega
  have h := super_3n_mod ((n - 1) / 3) ((n - 1) % 3) hr
  rwa [hdiv] at h

private lemma super3n_lb_gt_antiIdentity (n : ℕ) (hn : 10 ≤ n) :
    3 ^ n - 2 ^ (n + 1) + 2 <
      (if (n - 1) % 3 = 0 then 1 else if (n - 1) % 3 = 1 then 3 else 11) * 39 ^ ((n - 1) / 3) := by
  have hge12 : ∀ m : ℕ, 12 ≤ m →
      3 ^ m < (if (m - 1) % 3 = 0 then 1 else if (m - 1) % 3 = 1 then 3 else 11) * 39 ^ ((m - 1) / 3) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      by_cases h15 : m < 15
      · interval_cases m <;> norm_num
      · have hm3 : 12 ≤ m - 3 := by omega
        have hstep := ih (m - 3) (by omega) hm3
        have hdiv : (m - 1) / 3 = (m - 3 - 1) / 3 + 1 := by omega
        have hmod : (m - 1) % 3 = (m - 3 - 1) % 3 := by omega
        have hpow3 : 3 ^ m = 27 * 3 ^ (m - 3) := by
          have : m = (m - 3) + 3 := by omega
          conv_lhs => rw [this, pow_add]
          ring
        rw [hpow3, hdiv, hmod, pow_succ]
        set c := (if (m - 3 - 1) % 3 = 0 then 1 else if (m - 3 - 1) % 3 = 1 then 3 else 11)
        have hmul : 27 * 3 ^ (m - 3) < 27 * (c * 39 ^ ((m - 3 - 1) / 3)) :=
          Nat.mul_lt_mul_of_pos_left hstep (by norm_num)
        have hle : 27 * (c * 39 ^ ((m - 3 - 1) / 3)) ≤ c * (39 ^ ((m - 3 - 1) / 3) * 39) := by
          have : c * (39 ^ ((m - 3 - 1) / 3) * 39) = 39 * (c * 39 ^ ((m - 3 - 1) / 3)) := by ring
          rw [this]
          exact Nat.mul_le_mul_right _ (by norm_num)
        exact lt_of_lt_of_le hmul hle
  by_cases h12 : n < 12
  · interval_cases n <;> norm_num
  · have hstrict := hge12 n (by omega)
    have hsub : 3 ^ n - 2 ^ (n + 1) + 2 ≤ 3 ^ n := by
      have h2le : 2 ≤ 2 ^ (n + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hpow_le : 2 ^ (n + 1) ≤ 3 ^ n := by
        have haux : ∀ k : ℕ, 2 ≤ k → 2 ^ (k + 1) ≤ 3 ^ k := by
          intro k hk
          induction k with
          | zero => omega
          | succ k ih =>
            by_cases hk2 : k = 1
            · subst hk2; norm_num
            · have := ih (by omega)
              rw [pow_succ, pow_succ]
              omega
        exact haux n (by omega)
      omega
    exact lt_of_le_of_lt hsub hstrict

/-- **Headline Separation Theorem (`super_3n_beats_anti_identity`):**
    For EVERY integer `n ≥ 10`, there exists a symmetric `n × n` potential game (`A = Aᵀ`)
    whose number of pairwise distinct strictly regular Logit QREs at `λ = 1`
    **strictly exceeds** the anti-identity count `3^n - 2^(n+1) + 2`. -/
theorem super_3n_beats_anti_identity (n : ℕ) (hn : 10 ≤ n) :
    ∃ (A : Matrix (Fin n) (Fin n) ℝ),
      Aᵀ = A ∧
      ∃ S : Finset ((Fin n → ℝ) × (Fin n → ℝ)),
        3 ^ n - 2 ^ (n + 1) + 2 < S.card ∧
        ∀ pq ∈ S, IsRegularLogitQRE A A 1 pq.1 pq.2 := by
  obtain ⟨A, hsym, S, hcard, hreg⟩ := super_3n_all_n n (by omega)
  refine ⟨A, hsym, S, ?_, hreg⟩
  rw [hcard]
  exact super3n_lb_gt_antiIdentity n hn

end SlackDeformation

end LogitQRE2
