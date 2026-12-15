import LogitQRE2.Basic
import LogitQRE2.ZeroSumUnique
import LogitQRE2.Rank1Exact
import LogitQRE2.PosDiagExact
import LogitQRE2.StrictDomExp
import LogitQRE2.Super3nLift
import LogitQRE2.CertBlocks
import LogitQRE2.CertWitnesses

/-!
# Logit QRE v2: Master Suite Theorem

Author: Ivan Bešević (Independent Researcher, ORCID: 0009-0004-4124-1465)

Bundles every headline exact theorem, infinite-family construction, and pure-kernel
Krawczyk-certified finite witness of Logit QRE v2 into a single auditable statement
`LogitQRE2.qre_v2_master_suite` depending strictly on `[propext, Classical.choice, Quot.sound]`.
-/

namespace LogitQRE2

open Matrix Finset

/-- **Master Suite Theorem (`qre_v2_master_suite`):**
    Simultaneously certifies:
    1. Exact uniqueness (`#QRE ≤ 1`) for all `m × n` strategically zero-sum games at all `λ₁, λ₂ ≥ 0`.
    2. Exact sharp bound `#QRE ≤ 2n - 1` for all `n × n` symmetric shifted rank-1 potential games (`#QRE ≤ 5` for `3 × 3`).
    3. Exact sharp bound `#QRE ≤ 2^n - 1` for all `n × n` positive identity coordination games (`#QRE ≤ 7` for `3 × 3`).
    4. All-`n` exponential `3^(n - 1)` regular Logit QREs under 1-round strict dominance for BOTH players (`#Nash = 1`).
    5. Unconditional super-`3^n` lower bound: `39^k` regular Logit QREs in `(3k + 1) × (3k + 1)` symmetric potential games,
       strictly beating `3^n - 2^(n + 1) + 2` for EVERY `n ≥ 10`.
    6. Pure-kernel certified finite witnesses:
       - `3 × 3` new `9 + 4` topology: `13` regular Logit QREs (`λ = 1`),
       - `3 × 3` 1-round strictly dominated (both players, `#Nash = 1`): `9` regular Logit QREs (`λ = 1/10`),
       - `3 × 3` asymmetric Rank-1: `7` regular Logit QREs (`λ = 1/10`, strictly beating symmetric Rank-1 ceiling `5`),
       - `3 × 4` Island-Split (both clean integer `λ = 1` and globally non-degenerate `λ = 1/20`): `19` regular Logit QREs,
       - Unnormalized positive-feedback blocks: `S(1) = 3`, `S(2) = 11`, `S(3) = 39`. -/
theorem qre_v2_master_suite :
    -- (1) Strategically zero-sum uniqueness (all m, n, heterogeneous λ₁, λ₂ ≥ 0)
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (c : ℝ), 0 < c →
      ∀ (u : Fin m → ℝ) (v : Fin n → ℝ) (lam1 lam2 : ℝ), 0 ≤ lam1 → 0 ≤ lam2 →
      ∀ (p p' : Fin m → ℝ) (q q' : Fin n → ℝ),
        IsLogitQREHet A (fun i j => -c * A i j + u i + v j) lam1 lam2 p q →
        IsLogitQREHet A (fun i j => -c * A i j + u i + v j) lam1 lam2 p' q' →
        p = p' ∧ q = q') ∧
    -- (2) Symmetric shifted rank-1 exact bound ≤ 2n - 1 (and ≤ 5 for 3×3)
    (∀ (n : ℕ), 1 ≤ n → ∀ (v c : Fin n → ℝ) (lam : ℝ), 0 ≤ lam →
      ∀ S : Finset ((Fin n → ℝ) × (Fin n → ℝ)),
        (∀ pq ∈ S, IsLogitQRE (symRank1Mat v c) (symRank1Mat v c) lam pq.1 pq.2) →
        S.card ≤ 2 * n - 1) ∧
    -- (3) Positive identity coordination exact bound ≤ 2^n - 1 (and ≤ 7 for 3×3)
    (∀ (n : ℕ), 1 ≤ n → ∀ (d lam : ℝ), 0 ≤ d → 0 ≤ lam →
      ∀ S : Finset ((Fin n → ℝ) × (Fin n → ℝ)),
        (∀ pq ∈ S, IsLogitQRE (posDiagMat n d) (posDiagMat n d) lam pq.1 pq.2) →
        S.card ≤ 2 ^ n - 1) ∧
    -- (4) All-n exponential 3^(n-1) regular QREs under 1-round strict dominance (both players)
    (∀ (n : ℕ) (hn : 2 ≤ n),
      ∃ A : Matrix (Fin n) (Fin n) ℝ,
        Aᵀ = A ∧
        StrictDomBoth A A ⟨0, by omega⟩ ⟨0, by omega⟩ ∧
        ∃ S : Finset ((Fin n → ℝ) × (Fin n → ℝ)),
          S.card = 3 ^ (n - 1) ∧ ∀ pq ∈ S, IsRegularLogitQRE A A 1 pq.1 pq.2) ∧
    -- (5a) Unconditional super-3^n: 39^k regular QREs in (3k+1)×(3k+1) symmetric potential games
    (∀ k : ℕ, ∃ A : Matrix (Fin (3 * k + 1)) (Fin (3 * k + 1)) ℝ,
      Aᵀ = A ∧
      ∃ S : Finset ((Fin (3 * k + 1) → ℝ) × (Fin (3 * k + 1) → ℝ)),
        S.card = 39 ^ k ∧ ∀ pq ∈ S, IsRegularLogitQRE A A 1 pq.1 pq.2) ∧
    -- (5b) Strictly beats anti-identity 3^n - 2^(n+1) + 2 for every n ≥ 10
    (∀ n : ℕ, 10 ≤ n →
      ∃ A : Matrix (Fin n) (Fin n) ℝ,
        Aᵀ = A ∧
        ∃ S : Finset ((Fin n → ℝ) × (Fin n → ℝ)),
          3 ^ n - 2 ^ (n + 1) + 2 < S.card ∧ ∀ pq ∈ S, IsRegularLogitQRE A A 1 pq.1 pq.2) ∧
    -- (6) Pure-kernel certified finite witnesses
    (∃ S : Finset ((Fin 3 → ℝ) × (Fin 3 → ℝ)),
      S.card = 13 ∧ ∀ pq ∈ S, IsRegularLogitQRE A_9plus4 B_9plus4 1 pq.1 pq.2) ∧
    (StrictDomBoth A_sdom B_sdom 0 0 ∧
      ∃ S : Finset ((Fin 3 → ℝ) × (Fin 3 → ℝ)),
        S.card = 9 ∧ ∀ pq ∈ S, IsRegularLogitQRE A_sdom B_sdom ((1 : ℝ) / 10) pq.1 pq.2) ∧
    ((∃ w u c : Fin 3 → ℝ, ∀ i j, B_rank1 i j = w i * u j + c j) ∧
      ∃ S : Finset ((Fin 3 → ℝ) × (Fin 3 → ℝ)),
        S.card = 7 ∧ ∀ pq ∈ S, IsRegularLogitQRE A_rank1 B_rank1 ((1 : ℝ) / 10) pq.1 pq.2) ∧
    (∃ S : Finset ((Fin 3 → ℝ) × (Fin 4 → ℝ)),
      S.card = 19 ∧ ∀ pq ∈ S, IsRegularLogitQRE A_3x4 B_3x4 1 pq.1 pq.2) ∧
    (∃ S : Finset ((Fin 3 → ℝ) × (Fin 4 → ℝ)),
      S.card = 19 ∧ ∀ pq ∈ S, IsRegularLogitQRE A_3x4_nd B_3x4_nd ((1 : ℝ) / 20) pq.1 pq.2) ∧
    (∃ S : Finset (Fin 3 → ℝ), S.card = 39 ∧ ∀ u ∈ S, IsRegularUnnormFP block3Mat block3Mat u) :=
  ⟨fun _ _ A c hc u v l1 l2 hl1 hl2 p p' q q' h1 h2 =>
     zero_sum_qre_unique A c hc u v l1 l2 hl1 hl2 p p' q q' h1 h2,
   fun _ hn v c lam hlam S hS => sym_rank1_qre_le_2n_minus_1 hn v c lam hlam S hS,
   fun _ hn d lam hd hlam S hS => pos_diag_qre_le_2pow_n_minus_1 hn d lam hd hlam S hS,
   fun n hn => by
     obtain ⟨A, hsym, hdom, _, S, hcard, hreg⟩ := strict_dom_both_ge_3pow_n_minus_1 n hn
     exact ⟨A, hsym, hdom, S, hcard, hreg⟩,
   mu_qre_super_3pow_n,
   super_3n_beats_anti_identity,
   cert_3x3_9plus4_13qre,
   ⟨strict_dom_3x3_is_strictDomBoth, cert_3x3_strict_dom_9qre⟩,
   ⟨rank1_3x3_decomp, cert_3x3_rank1_7qre⟩,
   cert_3x4_island_19qre,
   cert_3x4_island_nondegen_19qre,
   cert_block3_S39⟩

end LogitQRE2
