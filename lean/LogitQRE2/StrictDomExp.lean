import LogitQRE2.Super3nLift

/-!
# Exponential `3^(n-1)` Regular Logit QREs Under 1-Round Strict Dominance (Both Players)

Author: Ivan Bešević (Independent Researcher, ORCID: 0009-0004-4124-1465)

Proves `strict_dom_both_ge_3pow_n_minus_1`: for EVERY integer `n ≥ 2`, there exists
an explicit symmetric `n × n` potential game `A = B = Aᵀ` in which:
1. Action `0 : Fin n` **strictly dominates every other action in 1 single round for BOTH
   players simultaneously** (`StrictDomBoth A A 0 0`).
2. Consequently `(pureVec 0, pureVec 0)` is the **unique Nash equilibrium** (`#Nash = 1`).
3. Yet at `λ = 1`, the game admits at least `3^(n - 1)` pairwise distinct **strictly regular**
   Logit QREs!

This establishes exponential `Θ(3^n)` Logit QRE multiplicity even in 1-round strictly
dominated games (strictly stronger than iterated dominance-solvability).
-/

namespace LogitQRE2

open Matrix Finset

/-! ### Permutation Equivariance of `IsRegularLogitQRE` and `StrictDomBoth` -/

private lemma softmax_comp_equiv {m : ℕ} (σ : Fin m ≃ Fin m) (v : Fin m → ℝ) :
    softmax (v ∘ σ.symm) = (softmax v) ∘ σ.symm := by
  ext i
  unfold softmax
  simp only [Function.comp_apply]
  congr 1
  exact Equiv.sum_comp σ.symm (fun k => Real.exp (v k))

private lemma reindex_mulVec_comp {m : ℕ} (σ : Fin m ≃ Fin m)
    (A : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) :
    (A.reindex σ σ).mulVec (v ∘ σ.symm) = (A.mulVec v) ∘ σ.symm := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
    Function.comp_apply]
  exact Equiv.sum_comp σ.symm (fun k => A (σ.symm i) k * v k)

private lemma softmaxJac_comp_mulVec {m : ℕ} (σ : Fin m ≃ Fin m)
    (x w : Fin m → ℝ) (i : Fin m) :
    (softmaxJac (x ∘ σ.symm)).mulVec (w ∘ σ.symm) i =
      (softmaxJac x).mulVec w (σ.symm i) := by
  rw [softmaxJac_mulVec, softmaxJac_mulVec]
  simp only [Function.comp_apply]
  congr 2
  exact Equiv.sum_comp σ.symm (fun k => x k * w k)

private lemma isRegularLogitQRE_reindex {m : ℕ} (σ : Fin m ≃ Fin m)
    {A B : Matrix (Fin m) (Fin m) ℝ} {lam : ℝ} {p q : Fin m → ℝ}
    (h : IsRegularLogitQRE A B lam p q) :
    IsRegularLogitQRE (A.reindex σ σ) (B.reindex σ σ) lam (p ∘ σ.symm) (q ∘ σ.symm) := by
  rcases h with ⟨⟨hp, hq⟩, hdet⟩
  have hBT : (B.reindex σ σ)ᵀ = Bᵀ.reindex σ σ := by
    ext i j; simp [Matrix.reindex_apply]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hsm : lam • (A.reindex σ σ).mulVec (q ∘ σ.symm) = (lam • A.mulVec q) ∘ σ.symm := by
      rw [reindex_mulVec_comp]; rfl
    rw [hsm, softmax_comp_equiv, ← hp]
  · have hsm : lam • (B.reindex σ σ)ᵀ.mulVec (p ∘ σ.symm) = (lam • Bᵀ.mulVec p) ∘ σ.symm := by
      rw [hBT, reindex_mulVec_comp]; rfl
    rw [hsm, softmax_comp_equiv, ← hq]
  · apply det_ne_zero_of_mulVec_injective
    intro z' hz'
    let zp' : Fin m → ℝ := fun i => z' (Sum.inl i)
    let zq' : Fin m → ℝ := fun j => z' (Sum.inr j)
    let z : Fin m ⊕ Fin m → ℝ := Sum.elim (zp' ∘ σ) (zq' ∘ σ)
    have hcomp_zq : zq' = (zq' ∘ σ) ∘ σ.symm := by ext j; simp
    have hcomp_zp : zp' = (zp' ∘ σ) ∘ σ.symm := by ext i; simp
    have hz_zero : (qreJacobian A B lam lam p q).mulVec z = 0 := by
      ext x
      cases x with
      | inl i =>
        have hi := congrFun hz' (Sum.inl (σ i))
        simp only [qreJacobian, Matrix.fromBlocks_mulVec, Sum.elim_inl, Pi.zero_apply,
          Matrix.one_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.neg_apply,
          Pi.smul_apply, smul_eq_mul] at hi ⊢
        have hmul1 : (softmaxJac (p ∘ σ.symm) * A.reindex σ σ).mulVec zq' (σ i) =
            (softmaxJac p * A).mulVec (zq' ∘ σ) i := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          conv_lhs => rw [hcomp_zq]
          rw [reindex_mulVec_comp, softmaxJac_comp_mulVec]
          simp
        change zp' (σ i) + -(lam * (softmaxJac p * A).mulVec (zq' ∘ σ) i) = 0
        rw [← hmul1]
        exact hi
      | inr j =>
        have hj := congrFun hz' (Sum.inr (σ j))
        simp only [qreJacobian, Matrix.fromBlocks_mulVec, Sum.elim_inr, Pi.zero_apply,
          Matrix.one_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.neg_apply,
          Pi.smul_apply, smul_eq_mul] at hj ⊢
        have hmul2 : (softmaxJac (q ∘ σ.symm) * (B.reindex σ σ)ᵀ).mulVec zp' (σ j) =
            (softmaxJac q * Bᵀ).mulVec (zp' ∘ σ) j := by
          rw [hBT, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          conv_lhs => rw [hcomp_zp]
          rw [reindex_mulVec_comp, softmaxJac_comp_mulVec]
          simp
        change -(lam * (softmaxJac q * Bᵀ).mulVec (zp' ∘ σ) j) + zq' (σ j) = 0
        rw [← hmul2]
        exact hj
    have hz0 : z = 0 := by
      set J := qreJacobian A B lam lam p q
      have hinv : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J (isUnit_iff_ne_zero.mpr hdet)
      calc z = (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ).mulVec z := (Matrix.one_mulVec z).symm
        _ = (J⁻¹ * J).mulVec z := by rw [hinv]
        _ = J⁻¹.mulVec (J.mulVec z) := (Matrix.mulVec_mulVec z J⁻¹ J).symm
        _ = 0 := by rw [hz_zero, Matrix.mulVec_zero]
    ext x
    cases x with
    | inl i =>
      have h0 := congrFun hz0 (Sum.inl (σ.symm i))
      simpa [z, zp'] using h0
    | inr j =>
      have h0 := congrFun hz0 (Sum.inr (σ.symm j))
      simpa [z, zq'] using h0

private lemma strictDomBoth_reindex {m : ℕ} (σ : Fin m ≃ Fin m)
    {A B : Matrix (Fin m) (Fin m) ℝ} {i₀ j₀ : Fin m}
    (h : StrictDomBoth A B i₀ j₀) :
    StrictDomBoth (A.reindex σ σ) (B.reindex σ σ) (σ i₀) (σ j₀) := by
  constructor
  · intro i hi j
    have hne : σ.symm i ≠ i₀ := fun heq => hi (by rw [← heq, Equiv.apply_symm_apply])
    simpa [Matrix.reindex_apply] using h.1 (σ.symm i) hne (σ.symm j)
  · intro j hj i
    have hne : σ.symm j ≠ j₀ := fun heq => hj (by rw [← heq, Equiv.apply_symm_apply])
    simpa [Matrix.reindex_apply] using h.2 (σ.symm j) hne (σ.symm i)

/-! ### Main Theorem: All-`n` Exponential `3^(n-1)` Regular QREs Under 1-Round Strict Dominance -/

private lemma strict_dom_both_ge_3pow_aux (N : ℕ) :
    ∃ (A : Matrix (Fin (1 * N + 1)) (Fin (1 * N + 1)) ℝ),
      Aᵀ = A ∧
      StrictDomBoth A A ⟨0, by omega⟩ ⟨0, by omega⟩ ∧
      (∀ p q : Fin (1 * N + 1) → ℝ,
        IsNash A A p q ↔ p = pureVec ⟨0, by omega⟩ ∧ q = pureVec ⟨0, by omega⟩) ∧
      ∃ S : Finset ((Fin (1 * N + 1) → ℝ) × (Fin (1 * N + 1) → ℝ)),
        S.card = 3 ^ N ∧ ∀ pq ∈ S, IsRegularLogitQRE A A 1 pq.1 pq.2 := by
  obtain ⟨S1, hS1_card, hS1⟩ := cert_block1_S3
  obtain ⟨U, hU_card, hU⟩ := unnorm_blockPow N hS1
  let M := blockPow N block1Mat
  have hM_sym : Mᵀ = M := by
    dsimp only [M]; rw [blockPow_transpose, block1Mat_transpose]
  have hM_nonpos : ∀ i j, M i j ≤ 0 := blockPow_nonpos N block1Mat_nonpos
  obtain ⟨Z₀, hZ₀_gt1, hlift⟩ := slack_pin_lift_regular M M U hU
  obtain ⟨S₀, hS₀_card, hS₀⟩ := hlift Z₀ le_rfl
  let A₀ := slackGame M Z₀
  have hA₀_sym : A₀ᵀ = A₀ := by
    dsimp only [A₀]; rw [slackGame_transpose, hM_sym]
  have hA₀_dom : StrictDomBoth A₀ A₀ (Fin.last (1 * N)) (Fin.last (1 * N)) :=
    slackGame_strictDomBoth hZ₀_gt1 hM_nonpos hM_nonpos
  let i0 : Fin (1 * N + 1) := ⟨0, by omega⟩
  let σ : Fin (1 * N + 1) ≃ Fin (1 * N + 1) := Equiv.swap i0 (Fin.last (1 * N))
  let A := A₀.reindex σ σ
  have hσ_last : σ (Fin.last (1 * N)) = i0 := Equiv.swap_apply_right _ _
  have hA_sym : Aᵀ = A := by
    ext i j
    simp only [A, Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact congrFun (congrFun hA₀_sym (σ.symm i)) (σ.symm j)
  have hA_dom : StrictDomBoth A A i0 i0 := by
    have h := strictDomBoth_reindex σ hA₀_dom
    rwa [hσ_last] at h
  have hA_nash : ∀ p q : Fin (1 * N + 1) → ℝ,
      IsNash A A p q ↔ p = pureVec i0 ∧ q = pureVec i0 :=
    fun p q => strictDomBoth_unique_nash hA_dom p q
  let permPair : ((Fin (1 * N + 1) → ℝ) × (Fin (1 * N + 1) → ℝ)) →
      ((Fin (1 * N + 1) → ℝ) × (Fin (1 * N + 1) → ℝ)) :=
    fun pq => (pq.1 ∘ σ.symm, pq.2 ∘ σ.symm)
  have hperm_inj : Function.Injective permPair := by
    intro ⟨p1, q1⟩ ⟨p2, q2⟩ h
    have hp : p1 ∘ σ.symm = p2 ∘ σ.symm := congrArg Prod.fst h
    have hq : q1 ∘ σ.symm = q2 ∘ σ.symm := congrArg Prod.snd h
    exact Prod.ext
      (by ext i; have := congrFun hp (σ i); simpa using this)
      (by ext j; have := congrFun hq (σ j); simpa using this)
  refine ⟨A, hA_sym, hA_dom, hA_nash, S₀.image permPair, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hperm_inj, hS₀_card, hU_card, hS1_card]
  · intro pq hpq
    obtain ⟨pq₀, hpq₀, rfl⟩ := Finset.mem_image.mp hpq
    exact isRegularLogitQRE_reindex σ (hS₀ pq₀ hpq₀)

/-- **Theorem (`strict_dom_both_ge_3pow_n_minus_1`):**
    For EVERY integer `n ≥ 2`, there exists a symmetric `n × n` potential game `A = Aᵀ`
    such that:
    1. Action `0 : Fin n` strictly dominates every other action in 1 single round for BOTH
       players simultaneously (`StrictDomBoth A A 0 0`);
    2. `(pureVec 0, pureVec 0)` is the unique Nash equilibrium (`#Nash = 1`);
    3. At `λ = 1`, the game admits at least `3^(n - 1)` pairwise distinct strictly regular
       Logit QREs! -/
theorem strict_dom_both_ge_3pow_n_minus_1 (n : ℕ) (hn : 2 ≤ n) :
    ∃ (A : Matrix (Fin n) (Fin n) ℝ),
      Aᵀ = A ∧
      StrictDomBoth A A ⟨0, by omega⟩ ⟨0, by omega⟩ ∧
      (∀ p q : Fin n → ℝ, IsNash A A p q ↔ p = pureVec ⟨0, by omega⟩ ∧ q = pureVec ⟨0, by omega⟩) ∧
      ∃ S : Finset ((Fin n → ℝ) × (Fin n → ℝ)),
        S.card = 3 ^ (n - 1) ∧ ∀ pq ∈ S, IsRegularLogitQRE A A 1 pq.1 pq.2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 1 * m + 1 := ⟨n - 1, by omega⟩
  have hsub : 1 * m + 1 - 1 = m := by omega
  rw [hsub]
  exact strict_dom_both_ge_3pow_aux m

end LogitQRE2
