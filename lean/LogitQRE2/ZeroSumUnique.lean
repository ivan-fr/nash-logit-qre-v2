import LogitQRE2.Basic

/-!
# Exact Uniqueness of Logit QRE for Strategically Zero-Sum Games

Author: Ivan Bešević (Independent Researcher, ORCID: 0009-0004-4124-1465)

Proves Theorem 2.1 (`zero_sum_qre_unique`): for every `m, n ≥ 1`, every real payoff
matrix `A : Matrix (Fin m) (Fin n) ℝ`, every `c > 0`, every row/column shift
`u : Fin m → ℝ`, `v : Fin n → ℝ`, with `B i j = -c * A i j + u i + v j`, and every
pair of heterogeneous rationality parameters `lam1, lam2 ≥ 0`, any two Logit QREs
of `(A, B; lam1, lam2)` coincide (`#QRE ≤ 1`, hence uniquely `1`).
-/

namespace LogitQRE2

open Matrix Finset

/-- **Theorem (Exact Uniqueness for Strategically Zero-Sum Games).**
    For any `A`, `c > 0`, shifts `u, v`, `B = -c A + u 1ᵀ + 1 vᵀ`, and arbitrary
    heterogeneous precisions `lam1, lam2 ≥ 0`, any two Logit QREs coincide. -/
theorem zero_sum_qre_unique {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (c : ℝ) (hc : 0 < c)
    (u : Fin m → ℝ) (v : Fin n → ℝ)
    (lam1 lam2 : ℝ) (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    (p p' : Fin m → ℝ) (q q' : Fin n → ℝ)
    (h1 : IsLogitQREHet A (fun i j => -c * A i j + u i + v j) lam1 lam2 p q)
    (h2 : IsLogitQREHet A (fun i j => -c * A i j + u i + v j) lam1 lam2 p' q') :
    p = p' ∧ q = q' := by
  let B : Matrix (Fin m) (Fin n) ℝ := fun i j => -c * A i j + u i + v j
  rcases h1 with ⟨hp, hq⟩
  rcases h2 with ⟨hp', hq'⟩
  -- Handle degenerate empty action sets
  by_cases hm : m = 0
  · subst hm
    have hpeq : p = p' := Subsingleton.elim p p'
    refine ⟨hpeq, ?_⟩
    rw [hq, hq', hpeq]
  by_cases hn : n = 0
  · subst hn
    have hqeq : q = q' := Subsingleton.elim q q'
    refine ⟨?_, hqeq⟩
    rw [hp, hp', hqeq]
  have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  -- Handle lam1 = 0 or lam2 = 0
  rcases eq_or_lt_of_le hlam1 with rfl | hlam1_pos
  · have hpeq : p = p' := by rw [hp, hp']; simp
    exact ⟨hpeq, by rw [hq, hq', hpeq]⟩
  rcases eq_or_lt_of_le hlam2 with rfl | hlam2_pos
  · have hqeq : q = q' := by rw [hq, hq']; simp
    exact ⟨by rw [hp, hp', hqeq], hqeq⟩
  -- Main case: lam1 > 0 and lam2 > 0
  have hp_pos : ∀ i, 0 < p i := fun i => hp ▸ softmax_pos _ i
  have hp'_pos : ∀ i, 0 < p' i := fun i => hp' ▸ softmax_pos _ i
  have hq_pos : ∀ j, 0 < q j := fun j => hq ▸ softmax_pos _ j
  have hq'_pos : ∀ j, 0 < q' j := fun j => hq' ▸ softmax_pos _ j
  have hsum_p : ∑ i : Fin m, (p i - p' i) = 0 := by
    rw [Finset.sum_sub_distrib, hp, hp', softmax_sum_one, softmax_sum_one, sub_self]
  have hsum_q : ∑ j : Fin n, (q j - q' j) = 0 := by
    rw [Finset.sum_sub_distrib, hq, hq', softmax_sum_one, softmax_sum_one, sub_self]
  -- Jeffreys divergence for Player 1
  have hJp : JeffreysDiv p p' =
      lam1 * ∑ i : Fin m, ∑ j : Fin n, (p i - p' i) * A i j * (q j - q' j) := by
    have h := JeffreysDiv_softmax_eq (lam1 • A.mulVec q) (lam1 • A.mulVec q')
    rw [← hp, ← hp'] at h
    rw [h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  -- Jeffreys divergence for Player 2
  have hJq : JeffreysDiv q q' =
      lam2 * ∑ i : Fin m, ∑ j : Fin n, (p i - p' i) * B i j * (q j - q' j) := by
    have h := JeffreysDiv_softmax_eq (lam2 • Bᵀ.mulVec p) (lam2 • Bᵀ.mulVec p')
    rw [← hq, ← hq'] at h
    rw [h, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  -- Shift terms vanish in the bilinear pairing
  have hshift_u : ∑ i : Fin m, ∑ j : Fin n, (p i - p' i) * u i * (q j - q' j) = 0 := by
    have : ∀ i : Fin m, ∑ j : Fin n, (p i - p' i) * u i * (q j - q' j) =
        (p i - p' i) * u i * ∑ j : Fin n, (q j - q' j) := fun i => (Finset.mul_sum ..).symm
    simp_rw [this, hsum_q, mul_zero, Finset.sum_const_zero]
  have hshift_v : ∑ i : Fin m, ∑ j : Fin n, (p i - p' i) * v j * (q j - q' j) = 0 := by
    rw [Finset.sum_comm]
    have : ∀ j : Fin n, ∑ i : Fin m, (p i - p' i) * v j * (q j - q' j) =
        (∑ i : Fin m, (p i - p' i)) * (v j * (q j - q' j)) := by
      intro j
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [this, hsum_p, zero_mul, Finset.sum_const_zero]
  -- Weighted sum of Jeffreys divergences vanishes
  have hcomb : (c / lam1) * JeffreysDiv p p' + (1 / lam2) * JeffreysDiv q q' = 0 := by
    rw [hJp, hJq]
    have h1 : (c / lam1) * (lam1 * ∑ i : Fin m, ∑ j : Fin n, (p i - p' i) * A i j * (q j - q' j)) =
        ∑ i : Fin m, ∑ j : Fin n, (p i - p' i) * (c * A i j) * (q j - q' j) := by
      have hne : lam1 ≠ 0 := ne_of_gt hlam1_pos
      rw [← mul_assoc, div_mul_cancel₀ c hne, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have h2 : (1 / lam2) * (lam2 * ∑ i : Fin m, ∑ j : Fin n, (p i - p' i) * B i j * (q j - q' j)) =
        ∑ i : Fin m, ∑ j : Fin n, (p i - p' i) * B i j * (q j - q' j) := by
      have hne : lam2 ≠ 0 := ne_of_gt hlam2_pos
      rw [← mul_assoc, div_mul_cancel₀ 1 hne, one_mul]
    rw [h1, h2, ← Finset.sum_add_distrib]
    have hinner : ∀ i : Fin m,
        (∑ j : Fin n, (p i - p' i) * (c * A i j) * (q j - q' j)) +
        (∑ j : Fin n, (p i - p' i) * B i j * (q j - q' j)) =
        (∑ j : Fin n, (p i - p' i) * u i * (q j - q' j)) +
        (∑ j : Fin n, (p i - p' i) * v j * (q j - q' j)) := by
      intro i
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [B]; ring
    simp_rw [hinner, Finset.sum_add_distrib, hshift_u, hshift_v, add_zero]
  have hJp_nn : 0 ≤ JeffreysDiv p p' := JeffreysDiv_nonneg hp_pos hp'_pos
  have hJq_nn : 0 ≤ JeffreysDiv q q' := JeffreysDiv_nonneg hq_pos hq'_pos
  have ht1_nn : 0 ≤ (c / lam1) * JeffreysDiv p p' := mul_nonneg (div_nonneg hc.le hlam1) hJp_nn
  have ht2_nn : 0 ≤ (1 / lam2) * JeffreysDiv q q' := mul_nonneg (div_nonneg zero_le_one hlam2) hJq_nn
  have ht1_eq : (c / lam1) * JeffreysDiv p p' = 0 := by linarith
  have ht2_eq : (1 / lam2) * JeffreysDiv q q' = 0 := by linarith
  have hJp_zero : JeffreysDiv p p' = 0 :=
    (mul_eq_zero.mp ht1_eq).resolve_left (ne_of_gt (div_pos hc hlam1_pos))
  have hJq_zero : JeffreysDiv q q' = 0 :=
    (mul_eq_zero.mp ht2_eq).resolve_left (ne_of_gt (div_pos zero_lt_one hlam2_pos))
  exact ⟨(JeffreysDiv_eq_zero_iff hp_pos hp'_pos).mp hJp_zero,
         (JeffreysDiv_eq_zero_iff hq_pos hq'_pos).mp hJq_zero⟩

/-- Cardinality corollary: any `Finset` of Logit QREs of a strategically zero-sum game
    has cardinality at most `1`. -/
theorem zero_sum_qre_card_le_one {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (c : ℝ) (hc : 0 < c)
    (u : Fin m → ℝ) (v : Fin n → ℝ)
    (lam1 lam2 : ℝ) (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    (S : Finset ((Fin m → ℝ) × (Fin n → ℝ)))
    (hS : ∀ pq ∈ S, IsLogitQREHet A (fun i j => -c * A i j + u i + v j) lam1 lam2 pq.1 pq.2) :
    S.card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  have h := zero_sum_qre_unique A c hc u v lam1 lam2 hlam1 hlam2 x.1 y.1 x.2 y.2 (hS x hx) (hS y hy)
  exact Prod.ext h.1 h.2

end LogitQRE2
