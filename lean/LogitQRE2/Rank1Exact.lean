import LogitQRE2.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Polynomial.Roots

/-!
# Exact Sharp Bound `#QRE ≤ 2n - 1` for Symmetric Shifted Rank-1 Potential Games

Author: Ivan Bešević (Independent Researcher, ORCID: 0009-0004-4124-1465)

Proves Theorem 2.2 (`sym_rank1_qre_le_2n_minus_1` and corollary `sym_rank1_3x3_le_5`):
1. A reusable Rolle root-counting lemma (`rolle_zeros_card_le`) and Pólya–Szegő
   exponential-polynomial root bound (`exp_poly_zeros_le`) via strong induction on
   the total degree-plus-one weight `∑ (deg P_i + 1)`.
2. Jeffreys symmetry (`p = q`) for every Logit QRE of a symmetric shifted rank-1
   potential game `A = B = v vᵀ + c 1ᵀ + 1 cᵀ` at any `λ ≥ 0`.
3. Reduction to `∑_{i=1}^n (v_i - t) exp(λ v_i t + λ c_i) = 0`, yielding the exact
   sharp upper bound `#QRE ≤ 2n - 1` for all `n ≥ 1` (and `#QRE ≤ 5` for `3 × 3`).
-/

namespace LogitQRE2

open Matrix Finset Polynomial

/-! ### 1. Rolle Root-Counting Lemma -/

/-- If `f` has derivative `f'` everywhere on `ℝ` and `S` is a finite set of `n + 1`
    zeros of `f`, then there exists a finite set `T` of `n` zeros of `f'` all strictly
    below `S.max'`. -/
lemma exists_deriv_zeros_card {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) :
    ∀ (n : ℕ) (S : Finset ℝ) (hne : S.Nonempty),
      S.card = n + 1 → (∀ x ∈ S, f x = 0) →
      ∃ T : Finset ℝ, T.card = n ∧ (∀ c ∈ T, f' c = 0) ∧ (∀ c ∈ T, c < S.max' hne)
  | 0, _, _, _, _ => ⟨∅, rfl, by simp, by simp⟩
  | n + 1, S, hne, hcard, hzeros => by
    let b := S.max' hne
    have hb_mem : b ∈ S := Finset.max'_mem S hne
    let S' := S.erase b
    have hS'_card : S'.card = n + 1 := by
      rw [Finset.card_erase_of_mem hb_mem, hcard]; omega
    have hS'_ne : S'.Nonempty := Finset.card_pos.mp (by omega)
    let a := S'.max' hS'_ne
    have ha_mem' : a ∈ S' := Finset.max'_mem S' hS'_ne
    have ha_ne_b : a ≠ b := (Finset.mem_erase.mp ha_mem').1
    have ha_mem : a ∈ S := Finset.erase_subset b S ha_mem'
    have hab : a < b := lt_of_le_of_ne (Finset.le_max' S a ha_mem) ha_ne_b
    have hcont : ContinuousOn f (Set.Icc a b) :=
      fun x _ => (hf x).continuousAt.continuousWithinAt
    have hfab : f a = f b := by rw [hzeros a ha_mem, hzeros b hb_mem]
    obtain ⟨c, hc_mem, hfc⟩ :=
      exists_hasDerivAt_eq_zero hab hcont hfab (fun x _ => hf x)
    obtain ⟨T', hT'_card, hT'_zeros, hT'_lt⟩ :=
      exists_deriv_zeros_card hf n S' hS'_ne hS'_card
        (fun x hx => hzeros x (Finset.erase_subset b S hx))
    have hc_not_mem : c ∉ T' := fun hcT => by
      have := hT'_lt c hcT
      linarith [hc_mem.1]
    refine ⟨insert c T', ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hc_not_mem, hT'_card]
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hfc
      · exact hT'_zeros x hx'
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hc_mem.2
      · exact lt_trans (hT'_lt x hx') hab

/-- Rolle bound: if every finite set of zeros of `f'` has card `≤ k`, then every
    finite set of zeros of `f` has card `≤ k + 1`. -/
lemma rolle_zeros_card_le {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) {k : ℕ}
    (hderiv : ∀ T : Finset ℝ, (∀ c ∈ T, f' c = 0) → T.card ≤ k)
    (S : Finset ℝ) (hS : ∀ x ∈ S, f x = 0) :
    S.card ≤ k + 1 := by
  by_cases h0 : S.card = 0
  · omega
  · have hne : S.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
    obtain ⟨T, hTcard, hTzeros, _⟩ :=
      exists_deriv_zeros_card hf (S.card - 1) S hne (by omega) hS
    have hle := hderiv T hTzeros
    omega

/-! ### 2. Pólya–Szegő Root Bound for Real Exponential Polynomials -/

/-- Evaluate a real exponential polynomial `∑ (v, P) ∈ L, P(t) * exp(v * t)`. -/
noncomputable def evalExpPoly (L : List (ℝ × Polynomial ℝ)) (t : ℝ) : ℝ :=
  (L.map fun vp => vp.2.eval t * Real.exp (vp.1 * t)).sum

/-- Total weight `∑ (v, P) ∈ L, (deg P + 1)` of a list of nonzero exponential terms. -/
def expPolyWeight (L : List (ℝ × Polynomial ℝ)) : ℕ :=
  (L.map fun vp => vp.2.natDegree + 1).sum

private lemma hasDerivAt_evalExpPoly (L : List (ℝ × Polynomial ℝ)) (t : ℝ) :
    HasDerivAt (evalExpPoly L)
      (evalExpPoly (L.map fun vp => (vp.1, vp.2.derivative + C vp.1 * vp.2)) t) t := by
  induction L with
  | nil =>
    change HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t
    exact hasDerivAt_const t (0 : ℝ)
  | cons vp rest ih =>
    rcases vp with ⟨v, P⟩
    have hP : HasDerivAt (fun x => P.eval x) (P.derivative.eval t) t := P.hasDerivAt t
    have hexp : HasDerivAt (fun x => Real.exp (v * x)) (Real.exp (v * t) * v) t := by
      have hmul : HasDerivAt (fun x => v * x) v t := by
        simpa using (hasDerivAt_id t).const_mul v
      exact hmul.exp
    have hterm : HasDerivAt (fun x => P.eval x * Real.exp (v * x))
        ((P.derivative + C v * P).eval t * Real.exp (v * t)) t := by
      convert hP.mul hexp using 1
      simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      ring
    have hadd := hterm.add ih
    exact hadd

private lemma evalExpPoly_mul_exp (L : List (ℝ × Polynomial ℝ)) (w t : ℝ) :
    evalExpPoly L t * Real.exp (w * t) =
      evalExpPoly (L.map fun vp => (vp.1 + w, vp.2)) t := by
  induction L with
  | nil => simp [evalExpPoly]
  | cons vp rest ih =>
    rcases vp with ⟨v, P⟩
    have hcons : evalExpPoly ((v, P) :: rest) t = P.eval t * Real.exp (v * t) + evalExpPoly rest t := rfl
    have hcons2 : evalExpPoly (((v, P) :: rest).map fun vp => (vp.1 + w, vp.2)) t =
        P.eval t * Real.exp ((v + w) * t) + evalExpPoly (rest.map fun vp => (vp.1 + w, vp.2)) t := rfl
    rw [hcons, hcons2, add_mul, ih]
    congr 1
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring

private lemma deriv_add_C_mul_ne_zero_and_deg {v : ℝ} {P : Polynomial ℝ}
    (hv : v ≠ 0) (hP : P ≠ 0) :
    P.derivative + C v * P ≠ 0 ∧ (P.derivative + C v * P).natDegree = P.natDegree := by
  have hCv : C v ≠ 0 := Polynomial.C_ne_zero.mpr hv
  have hCvP : C v * P ≠ 0 := mul_ne_zero hCv hP
  have hdeg_CvP : (C v * P).natDegree = P.natDegree := by
    rw [Polynomial.natDegree_C_mul hv]
  by_cases h0 : P.natDegree = 0
  · have hder0 : P.derivative = 0 := Polynomial.derivative_eq_zero.mpr h0
    rw [hder0, zero_add]
    exact ⟨hCvP, hdeg_CvP⟩
  · have hlt : P.derivative.natDegree < (C v * P).natDegree := by
      rw [hdeg_CvP]
      exact Polynomial.natDegree_derivative_lt h0
    have hdeg_eq : (P.derivative + C v * P).natDegree = (C v * P).natDegree := by
      rw [add_comm]
      exact Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt
    have hne : P.derivative + C v * P ≠ 0 := by
      intro hzero
      rw [hzero, Polynomial.natDegree_zero] at hdeg_eq
      omega
    exact ⟨hne, hdeg_eq.trans hdeg_CvP⟩

/-- **Pólya–Szegő Exponential-Polynomial Root Bound.**
    Any nonempty real exponential polynomial `∑_{i=1}^k P_i(t) e^{v_i t}` with pairwise
    distinct exponents `v_i` and nonzero polynomials `P_i` has at most
    `(∑_i (deg P_i + 1)) - 1` real roots. -/
theorem exp_poly_zeros_le :
    ∀ (W : ℕ) (L : List (ℝ × Polynomial ℝ)),
      L ≠ [] →
      expPolyWeight L = W →
      L.Pairwise (fun a b => a.1 ≠ b.1) →
      (∀ vp ∈ L, vp.2 ≠ 0) →
      ∀ S : Finset ℝ, (∀ t ∈ S, evalExpPoly L t = 0) → S.card ≤ W - 1
  | W, [], hne, _, _, _, _, _ => absurd rfl hne
  | W, [(v, P)], _, hW, _, hnz, S, hS => by
    have hP : P ≠ 0 := hnz (v, P) List.mem_cons_self
    have hW_eq : P.natDegree + 1 = W := by simpa [expPolyWeight] using hW
    have hsub : S ⊆ P.roots.toFinset := by
      intro t ht
      have hev : P.eval t * Real.exp (v * t) = 0 := by
        simpa [evalExpPoly] using hS t ht
      have hroot : P.eval t = 0 := (mul_eq_zero.mp hev).resolve_right (ne_of_gt (Real.exp_pos _))
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
      exact hroot
    have hle1 : S.card ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    have hle2 : P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le P.roots
    have hle3 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
    omega
  | W, (v0, P0) :: vp1 :: rest, _, hW, hpair, hnz, S, hS => by
    let tail := vp1 :: rest
    have hP0 : P0 ≠ 0 := hnz (v0, P0) List.mem_cons_self
    have htail_nz : ∀ vp ∈ tail, vp.2 ≠ 0 := fun vp hvp => hnz vp (List.mem_cons_of_mem _ hvp)
    have hpair_cons := List.pairwise_cons.mp hpair
    have hv0_ne : ∀ vp ∈ tail, vp.1 ≠ v0 := fun vp hvp => (hpair_cons.1 vp hvp).symm
    have htail_pair : tail.Pairwise (fun a b => a.1 ≠ b.1) := hpair_cons.2
    -- Shift exponents by -v0 so the leading term has exponent 0
    let Lshift : List (ℝ × Polynomial ℝ) :=
      (0, P0) :: tail.map (fun vp => (vp.1 - v0, vp.2))
    have hshift_zeros : ∀ t ∈ S, evalExpPoly Lshift t = 0 := by
      intro t ht
      have hmul : evalExpPoly ((v0, P0) :: tail) t * Real.exp (-v0 * t) = 0 := by
        rw [hS t ht, zero_mul]
      rw [evalExpPoly_mul_exp] at hmul
      have heqL : ((v0, P0) :: tail).map (fun vp => (vp.1 + -v0, vp.2)) = Lshift := by
        simp only [Lshift, List.map_cons, add_neg_cancel, sub_eq_add_neg]
      rwa [heqL] at hmul
    -- Differentiate Lshift once
    let tail' : List (ℝ × Polynomial ℝ) :=
      tail.map fun vp => (vp.1 - v0, vp.2.derivative + C (vp.1 - v0) * vp.2)
    have htail'_nz : ∀ vp ∈ tail', vp.2 ≠ 0 := by
      intro vp hvp
      rcases List.mem_map.mp hvp with ⟨q, hq, rfl⟩
      have hsub_ne : q.1 - v0 ≠ 0 := sub_ne_zero.mpr (hv0_ne q hq)
      exact (deriv_add_C_mul_ne_zero_and_deg hsub_ne (htail_nz q hq)).1
    have htail'_pair : tail'.Pairwise (fun a b => a.1 ≠ b.1) := by
      dsimp only [tail']
      rw [List.pairwise_map]
      exact htail_pair.imp fun {a b} hab => by
        intro heq; exact hab (by linarith)
    have htail'_ne0 : ∀ vp ∈ tail', vp.1 ≠ 0 := by
      intro vp hvp
      rcases List.mem_map.mp hvp with ⟨q, hq, rfl⟩
      exact sub_ne_zero.mpr (hv0_ne q hq)
    have htail'_weight : expPolyWeight tail' = expPolyWeight tail := by
      dsimp only [expPolyWeight, tail']
      rw [List.map_map]
      congr 1
      refine List.map_congr_left fun q hq => ?_
      have hsub_ne : q.1 - v0 ≠ 0 := sub_ne_zero.mpr (hv0_ne q hq)
      have hdeg := (deriv_add_C_mul_ne_zero_and_deg hsub_ne (htail_nz q hq)).2
      show (q.2.derivative + C (q.1 - v0) * q.2).natDegree + 1 = q.2.natDegree + 1
      omega
    have hW_split : W = (P0.natDegree + 1) + expPolyWeight tail := by
      rw [← hW]; rfl
    have hW_ge2 : 2 ≤ W := by
      have htail_ge1 : 1 ≤ expPolyWeight tail := by
        simp only [tail, expPolyWeight, List.map_cons, List.sum_cons]
        omega
      omega
    -- Case split on whether P0.natDegree = 0
    by_cases hdeg0 : P0.natDegree = 0
    · -- Derivative kills P0 completely; apply IH to tail' (weight W - 1)
      have hder0 : P0.derivative = 0 := Polynomial.derivative_eq_zero.mpr hdeg0
      have hderiv : ∀ t, HasDerivAt (evalExpPoly Lshift) (evalExpPoly tail' t) t := by
        intro t
        have hd := hasDerivAt_evalExpPoly Lshift t
        convert hd using 1
        simp only [Lshift, tail', evalExpPoly, List.map_cons, List.map_map, List.sum_cons,
          hder0, map_zero, zero_mul, add_zero, Polynomial.eval_zero, zero_add]
        rfl
      have hIH := exp_poly_zeros_le (W - 1) tail'
        (by simp [tail', tail])
        (by rw [htail'_weight]; omega)
        htail'_pair htail'_nz
      have hrolle := rolle_zeros_card_le hderiv hIH S hshift_zeros
      omega
    · -- P0.derivative ≠ 0 with natDegree = P0.natDegree - 1; apply IH to (0, P0') :: tail'
      have hP0'_ne : P0.derivative ≠ 0 := by
        intro hzero
        exact hdeg0 (Polynomial.derivative_eq_zero.mp hzero)
      have hP0'_deg : P0.derivative.natDegree + 1 = P0.natDegree := by
        have hlt : P0.derivative.natDegree < P0.natDegree := Polynomial.natDegree_derivative_lt hdeg0
        have hge : P0.natDegree - 1 ≤ P0.derivative.natDegree := by
          have hnz_coeff : P0.leadingCoeff * (P0.natDegree : ℝ) ≠ 0 := by
            refine mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP0) ?_
            exact Nat.cast_ne_zero.mpr hdeg0
          have hcoeff : P0.derivative.coeff (P0.natDegree - 1) ≠ 0 := by
            rw [Polynomial.coeff_derivative]
            have hsub : P0.natDegree - 1 + 1 = P0.natDegree := by omega
            have hcast : ((P0.natDegree - 1 : ℕ) : ℝ) + 1 = (P0.natDegree : ℝ) := by
              exact_mod_cast hsub
            rw [hsub, hcast]
            exact hnz_coeff
          exact Polynomial.le_natDegree_of_ne_zero hcoeff
        omega
      let L' : List (ℝ × Polynomial ℝ) := (0, P0.derivative) :: tail'
      have hderiv : ∀ t, HasDerivAt (evalExpPoly Lshift) (evalExpPoly L' t) t := by
        intro t
        have hd := hasDerivAt_evalExpPoly Lshift t
        convert hd using 1
        simp only [Lshift, L', tail', evalExpPoly, List.map_cons, List.map_map, List.sum_cons,
          map_zero, zero_mul, add_zero]
        rfl
      have hL'_pair : L'.Pairwise (fun a b => a.1 ≠ b.1) :=
        List.pairwise_cons.mpr ⟨fun vp hvp => (htail'_ne0 vp hvp).symm, htail'_pair⟩
      have hL'_nz : ∀ vp ∈ L', vp.2 ≠ 0 := by
        intro vp hvp
        rcases List.mem_cons.mp hvp with rfl | hvp'
        · exact hP0'_ne
        · exact htail'_nz vp hvp'
      have hL'_weight : expPolyWeight L' = W - 1 := by
        simp only [L', expPolyWeight, List.map_cons, List.sum_cons]
        change (P0.derivative.natDegree + 1) + expPolyWeight tail' = W - 1
        rw [hP0'_deg, htail'_weight]
        omega
      have hIH := exp_poly_zeros_le (W - 1) L' (List.cons_ne_nil _ _) hL'_weight hL'_pair hL'_nz
      have hrolle := rolle_zeros_card_le hderiv hIH S hshift_zeros
      omega
termination_by W => W

/-! ### 3. Symmetric Shifted Rank-1 Potential Games (`#QRE ≤ 2n - 1`) -/

/-- The symmetric shifted rank-1 payoff matrix `A_{ij} = v_i v_j + c_i + c_j`. -/
def symRank1Mat {n : ℕ} (v c : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => v i * v j + c i + c j

lemma symRank1Mat_transpose {n : ℕ} (v c : Fin n → ℝ) :
    (symRank1Mat v c)ᵀ = symRank1Mat v c := by
  ext i j; simp [symRank1Mat]; ring

/-- Every Logit QRE of a symmetric shifted rank-1 potential game is symmetric (`p = q`). -/
lemma sym_rank1_qre_symmetric {n : ℕ} (v c : Fin n → ℝ) (lam : ℝ) (hlam : 0 ≤ lam)
    (p q : Fin n → ℝ) (h : IsLogitQRE (symRank1Mat v c) (symRank1Mat v c) lam p q) :
    p = q := by
  by_cases hn : n = 0
  · subst hn; exact Subsingleton.elim p q
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  rcases h with ⟨hp, hq⟩
  rw [symRank1Mat_transpose] at hq
  have hp_pos : ∀ i, 0 < p i := fun i => hp ▸ softmax_pos _ i
  have hq_pos : ∀ i, 0 < q i := fun i => hq ▸ softmax_pos _ i
  have hsum_pq : ∑ i : Fin n, (p i - q i) = 0 := by
    rw [Finset.sum_sub_distrib, hp, hq, softmax_sum_one, softmax_sum_one, sub_self]
  have hJ : JeffreysDiv p q = -lam * (∑ i : Fin n, v i * (p i - q i)) ^ 2 := by
    have h := JeffreysDiv_softmax_eq (lam • (symRank1Mat v c).mulVec q) (lam • (symRank1Mat v c).mulVec p)
    rw [← hp, ← hq] at h
    rw [h]
    have hdiff : ∀ i : Fin n,
        (lam • (symRank1Mat v c).mulVec q) i - (lam • (symRank1Mat v c).mulVec p) i =
        -lam * (v i * (∑ j : Fin n, v j * (p j - q j)) + ∑ j : Fin n, c j * (p j - q j)) := by
      intro i
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, symRank1Mat]
      have hsub : (∑ j : Fin n, (v i * v j + c i + c j) * q j) -
          (∑ j : Fin n, (v i * v j + c i + c j) * p j) =
          -(v i * (∑ j : Fin n, v j * (p j - q j)) +
            c i * (∑ j : Fin n, (p j - q j)) +
            ∑ j : Fin n, c j * (p j - q j)) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [← mul_sub, hsub, hsum_pq, mul_zero, add_zero]
      ring
    simp_rw [hdiff]
    set S1 : ℝ := ∑ j : Fin n, v j * (p j - q j)
    set S2 : ℝ := ∑ j : Fin n, c j * (p j - q j)
    have hsplit : ∀ i : Fin n,
        (p i - q i) * (-lam * (v i * S1 + S2)) =
        (-lam * S1) * (v i * (p i - q i)) + (-lam * S2) * (p i - q i) := fun i => by ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_pq, mul_zero, add_zero]
    dsimp only [S1]; ring
  have hnn : 0 ≤ JeffreysDiv p q := JeffreysDiv_nonneg hp_pos hq_pos
  have hnp : JeffreysDiv p q ≤ 0 := by
    rw [hJ]
    nlinarith [sq_nonneg (∑ i : Fin n, v i * (p i - q i))]
  exact (JeffreysDiv_eq_zero_iff hp_pos hq_pos).mp (le_antisymm hnp hnn)

/-- **Theorem (Exact Sharp Bound for Symmetric Shifted Rank-1 Potential Games).**
    For every `n ≥ 1`, every `v, c : Fin n → ℝ`, and every `lam ≥ 0`, any finite set
    of Logit QREs of `A = B = v vᵀ + c 1ᵀ + 1 cᵀ` has cardinality at most `2n - 1`. -/
theorem sym_rank1_qre_le_2n_minus_1 {n : ℕ} (hn : 1 ≤ n)
    (v c : Fin n → ℝ) (lam : ℝ) (hlam : 0 ≤ lam)
    (S : Finset ((Fin n → ℝ) × (Fin n → ℝ)))
    (hS : ∀ pq ∈ S, IsLogitQRE (symRank1Mat v c) (symRank1Mat v c) lam pq.1 pq.2) :
    S.card ≤ 2 * n - 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · -- lam = 0: unique uniform QRE
    have hle1 : S.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      have hx' := hS x hx
      have hy' := hS y hy
      rcases hx' with ⟨hx1, hx2⟩
      rcases hy' with ⟨hy1, hy2⟩
      ext i
      · rw [hx1, hy1]; simp
      · rw [hx2, hy2]; simp
    omega
  -- lam > 0: every QRE has p = q = softmax (fun i => lam * (v i * t + c i)) where t = ∑ v i * p i
  let tOf : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun pq => ∑ i : Fin n, v i * pq.1 i
  have hparam : ∀ pq ∈ S,
      pq.1 = softmax (fun i => lam * (v i * tOf pq + c i)) ∧ pq.2 = pq.1 := by
    intro pq hpq
    have hsym := sym_rank1_qre_symmetric v c lam hlam pq.1 pq.2 (hS pq hpq)
    refine ⟨?_, hsym.symm⟩
    have hp := (hS pq hpq).1
    rw [← hsym] at hp
    have hsum_p : ∑ j : Fin n, pq.1 j = 1 := by rw [hp]; exact softmax_sum_one _
    set shift : ℝ := lam * ∑ j : Fin n, c j * pq.1 j
    have harg : lam • (symRank1Mat v c).mulVec pq.1 =
        fun i => lam * (v i * tOf pq + c i) + shift := by
      ext i
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, symRank1Mat, tOf, shift]
      have h1 : ∑ j : Fin n, (v i * v j + c i + c j) * pq.1 j =
          v i * (∑ j : Fin n, v j * pq.1 j) + c i * (∑ j : Fin n, pq.1 j) +
            ∑ j : Fin n, c j * pq.1 j := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1, hsum_p, mul_one]
      ring
    rw [hp, harg, softmax_shift_invariant]
  -- Map tOf is injective on S
  have hinj : Set.InjOn tOf ↑S := by
    intro x hx y hy hxy
    have hx' := hparam x hx
    have hy' := hparam y hy
    have hp_eq : x.1 = y.1 := by rw [hx'.1, hy'.1, hxy]
    exact Prod.ext hp_eq (by rw [hx'.2, hy'.2, hp_eq])
  -- Each t = tOf pq is a root of ∑_i (v i - t) * exp (lam * v i * t + lam * c i) = 0
  have hroot_sum : ∀ pq ∈ S,
      ∑ i : Fin n, (v i - tOf pq) * Real.exp (lam * v i * tOf pq + lam * c i) = 0 := by
    intro pq hpq
    have hp_eq := (hparam pq hpq).1
    set t := tOf pq
    let w : Fin n → ℝ := fun i => lam * (v i * t + c i)
    have hZ : 0 < ∑ j : Fin n, Real.exp (w j) := sum_exp_pos w
    have hZ_ne : ∑ j : Fin n, Real.exp (w j) ≠ 0 := ne_of_gt hZ
    have ht_eq : t = (∑ i : Fin n, v i * Real.exp (w i)) / (∑ j : Fin n, Real.exp (w j)) := by
      calc t = ∑ i : Fin n, v i * softmax w i := by
              change ∑ i : Fin n, v i * pq.1 i = _
              rw [hp_eq]
        _ = ∑ i : Fin n, (v i * Real.exp (w i)) / (∑ j : Fin n, Real.exp (w j)) := by
            refine Finset.sum_congr rfl fun i _ => by unfold softmax; ring
        _ = (∑ i : Fin n, v i * Real.exp (w i)) / (∑ j : Fin n, Real.exp (w j)) :=
            (Finset.sum_div ..).symm
    have hmul : t * ∑ j : Fin n, Real.exp (w j) = ∑ i : Fin n, v i * Real.exp (w i) := by
      exact (eq_div_iff hZ_ne).mp ht_eq
    have hexp_eq : ∀ i : Fin n, lam * v i * t + lam * c i = w i := fun i => by
      dsimp only [w]; ring
    simp_rw [hexp_eq, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hmul, sub_self]
  -- Group terms by distinct exponents u = lam * v i
  let expsFinset : Finset ℝ := Finset.univ.image (fun i : Fin n => lam * v i)
  let expsList : List ℝ := expsFinset.toList
  have hexps_nodup : expsList.Nodup := Finset.nodup_toList expsFinset
  have hexps_len : expsList.length ≤ n := by
    calc expsList.length = expsFinset.card := Finset.length_toList expsFinset
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := Fintype.card_fin n
  have hexps_ne : expsList ≠ [] := by
    intro hnil
    have hcard0 : expsFinset.card = 0 := by
      rw [← Finset.length_toList expsFinset]
      exact congrArg List.length hnil
    have hmem : lam * v ⟨0, hn⟩ ∈ expsFinset :=
      Finset.mem_image.mpr ⟨⟨0, hn⟩, Finset.mem_univ _, rfl⟩
    exact absurd (Finset.card_pos.mpr ⟨_, hmem⟩) (by omega)
  let coeffOf : ℝ → ℝ := fun u =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => lam * v i = u), Real.exp (lam * c i)
  have hcoeff_pos : ∀ u ∈ expsList, 0 < coeffOf u := by
    intro u hu
    have hu' : u ∈ expsFinset := Finset.mem_toList.mp hu
    obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp hu'
    exact Finset.sum_pos (fun i _ => Real.exp_pos _)
      ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  let polyOf : ℝ → Polynomial ℝ := fun u =>
    C (coeffOf u * (u / lam)) - C (coeffOf u) * X
  have hpoly_ne : ∀ u ∈ expsList, polyOf u ≠ 0 := by
    intro u hu hzero
    have h1 := congrArg (fun P => P.coeff 1) hzero
    simp only [polyOf, Polynomial.coeff_sub, Polynomial.coeff_C, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_one, mul_one, zero_sub, Polynomial.coeff_zero, one_ne_zero,
      ↓reduceIte, neg_eq_zero] at h1
    linarith [hcoeff_pos u hu]
  have hpoly_deg : ∀ u ∈ expsList, (polyOf u).natDegree = 1 := by
    intro u hu
    have hc_ne : coeffOf u ≠ 0 := ne_of_gt (hcoeff_pos u hu)
    apply le_antisymm
    · refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
      · rw [Polynomial.natDegree_C]; omega
      · exact le_trans (Polynomial.natDegree_mul_le) (by simp)
    · apply Polynomial.le_natDegree_of_ne_zero
      simp only [polyOf, Polynomial.coeff_sub, Polynomial.coeff_C, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_one, mul_one, zero_sub, one_ne_zero, ↓reduceIte]
      exact neg_ne_zero.mpr hc_ne
  let L : List (ℝ × Polynomial ℝ) := expsList.map (fun u => (u, polyOf u))
  have hL_ne : L ≠ [] := by
    intro h; exact hexps_ne (List.map_eq_nil_iff.mp h)
  have hL_pair : L.Pairwise (fun a b => a.1 ≠ b.1) := by
    dsimp only [L]
    rw [List.pairwise_map]
    exact hexps_nodup
  have hL_nz : ∀ vp ∈ L, vp.2 ≠ 0 := by
    intro vp hvp
    rcases List.mem_map.mp hvp with ⟨u, hu, rfl⟩
    exact hpoly_ne u hu
  have hL_weight : expPolyWeight L = 2 * expsList.length := by
    dsimp only [expPolyWeight, L]
    rw [List.map_map]
    have hmap : expsList.map ((fun vp : ℝ × Polynomial ℝ => vp.2.natDegree + 1) ∘
        fun u => (u, polyOf u)) = expsList.map (fun _ => 2) := by
      refine List.map_congr_left fun u hu => ?_
      simp [Function.comp, hpoly_deg u hu]
    rw [hmap, List.map_const', List.sum_replicate, smul_eq_mul]
    ring
  have heval_eq : ∀ t : ℝ,
      evalExpPoly L t = ∑ i : Fin n, (v i - t) * Real.exp (lam * v i * t + lam * c i) := by
    intro t
    have hLsum : evalExpPoly L t =
        ∑ u ∈ expsFinset, (polyOf u).eval t * Real.exp (u * t) := by
      unfold evalExpPoly
      dsimp only [L]
      rw [List.map_map, Finset.sum_eq_multiset_sum, ← Finset.coe_toList expsFinset,
          Multiset.map_coe, Multiset.sum_coe]
      rfl
    rw [hLsum]
    have hpart : ∑ i : Fin n, (v i - t) * Real.exp (lam * v i * t + lam * c i) =
        ∑ u ∈ expsFinset, ∑ i ∈ Finset.univ.filter (fun i : Fin n => lam * v i = u),
          (v i - t) * Real.exp (lam * v i * t + lam * c i) := by
      symm
      exact Finset.sum_fiberwise_of_maps_to
        (fun i _ => Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩) _
    rw [hpart]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hinner : ∑ i ∈ Finset.univ.filter (fun i : Fin n => lam * v i = u),
        (v i - t) * Real.exp (lam * v i * t + lam * c i) =
        (u / lam - t) * Real.exp (u * t) * coeffOf u := by
      dsimp only [coeffOf]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hiu : lam * v i = u := (Finset.mem_filter.mp hi).2
      have hvi : v i = u / lam := by
        rw [eq_div_iff (ne_of_gt hlam_pos)]; linarith
      rw [hiu, hvi, Real.exp_add]
      ring
    rw [hinner]
    simp only [polyOf, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    ring
  -- Apply Pólya–Szegő bound to S.image tOf
  have hT_zeros : ∀ t ∈ S.image tOf, evalExpPoly L t = 0 := by
    intro t ht
    obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.mp ht
    rw [heval_eq, hroot_sum pq hpq]
  have hT_card := exp_poly_zeros_le (2 * expsList.length) L hL_ne hL_weight hL_pair hL_nz
    (S.image tOf) hT_zeros
  have hcard_eq : (S.image tOf).card = S.card := Finset.card_image_of_injOn hinj
  omega

/-- Exact sharp `3 × 3` corollary: every symmetric shifted rank-1 potential `3 × 3` game
    has at most `5` Logit QREs at any `λ ≥ 0`. -/
theorem sym_rank1_3x3_le_5 (v c : Fin 3 → ℝ) (lam : ℝ) (hlam : 0 ≤ lam)
    (S : Finset ((Fin 3 → ℝ) × (Fin 3 → ℝ)))
    (hS : ∀ pq ∈ S, IsLogitQRE (symRank1Mat v c) (symRank1Mat v c) lam pq.1 pq.2) :
    S.card ≤ 5 :=
  sym_rank1_qre_le_2n_minus_1 (by norm_num) v c lam hlam S hS

end LogitQRE2
