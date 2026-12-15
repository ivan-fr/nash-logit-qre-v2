import LogitQRE2.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Exact Sharp Bound `#QRE ≤ 2^n - 1` for Positive Identity Coordination Games

Author: Ivan Bešević (Independent Researcher, ORCID: 0009-0004-4124-1465)

Proves Theorem 2.4 (`pos_diag_qre_le_2pow_n_minus_1` and corollary `pos_diag_3x3_le_7`):
For every `n ≥ 1`, every `d ≥ 0`, and every `λ ≥ 0`, the symmetric positive identity
coordination game `A = B = d • I_n` admits at most `2^n - 1` Logit QREs (exact `≤ 7`
for `3 × 3`).

Proof structure (100% elementary, zero implicit differentiation):
1. Jeffreys symmetry (`p = q`) for all `d ≥ 0, λ ≥ 0`.
2. Direct closed-form parameterization of the two branches of `x - log x = w > 1` by `s > 0`:
   `b(s) = s / (e^s - 1) ∈ (0, 1)` and `a(s) = s e^s / (e^s - 1) > 1`.
3. Exact 4-line calculus proof that `R(s) = e^s (e^s - 1 - s) / (s e^s - e^s + 1)` satisfies
   `R(s) > 1` and `R'(s) > 0` on `(0, ∞)`.
4. Exact root count of `F_k(s) = k a(s) + (n - k) b(s) = d` for each subset `T ⊆ Fin n`,
   summing over all `2^n` subsets to `≤ 2^n - 1` across `d > n`, `d = n`, and `0 < d < n`.
-/

namespace LogitQRE2

open Matrix Finset Set Filter Topology

/-- Positive identity coordination payoff matrix `d • I_n`. -/
def posDiagMat (n : ℕ) (d : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  d • (1 : Matrix (Fin n) (Fin n) ℝ)

lemma posDiagMat_transpose (n : ℕ) (d : ℝ) : (posDiagMat n d)ᵀ = posDiagMat n d := by
  simp [posDiagMat]

lemma posDiagMat_mulVec {n : ℕ} (d : ℝ) (v : Fin n → ℝ) (i : Fin n) :
    (posDiagMat n d).mulVec v i = d * v i := by
  simp [posDiagMat, Matrix.smul_mulVec]

/-! ### 1. Jeffreys Symmetry (`p = q`) -/

lemma pos_diag_qre_symmetric {n : ℕ} (d lam : ℝ) (hd : 0 ≤ d) (hlam : 0 ≤ lam)
    (p q : Fin n → ℝ) (h : IsLogitQRE (posDiagMat n d) (posDiagMat n d) lam p q) :
    p = q := by
  by_cases hn : n = 0
  · subst hn; exact Subsingleton.elim p q
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  rcases h with ⟨hp, hq⟩
  rw [posDiagMat_transpose] at hq
  have hp_pos : ∀ i, 0 < p i := fun i => hp ▸ softmax_pos _ i
  have hq_pos : ∀ i, 0 < q i := fun i => hq ▸ softmax_pos _ i
  have hJ : JeffreysDiv p q = -(lam * d) * ∑ i : Fin n, (p i - q i) ^ 2 := by
    have h := JeffreysDiv_softmax_eq (lam • (posDiagMat n d).mulVec q) (lam • (posDiagMat n d).mulVec p)
    rw [← hp, ← hq] at h
    rw [h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, posDiagMat_mulVec]
    ring
  have hnn : 0 ≤ JeffreysDiv p q := JeffreysDiv_nonneg hp_pos hq_pos
  have hsq : 0 ≤ ∑ i : Fin n, (p i - q i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hld : 0 ≤ lam * d := mul_nonneg hlam hd
  have hnp : JeffreysDiv p q ≤ 0 := by rw [hJ]; nlinarith
  exact (JeffreysDiv_eq_zero_iff hp_pos hq_pos).mp (le_antisymm hnp hnn)

/-! ### 2. Explicit Branch Parameterization & Monotonicity of `R(s)` -/

/-- Lower branch `b(s) = s / (exp s - 1) ∈ (0, 1)` for `s > 0`. -/
noncomputable def branchB (s : ℝ) : ℝ := s / (Real.exp s - 1)

/-- Upper branch `a(s) = s * exp s / (exp s - 1) > 1` for `s > 0`. -/
noncomputable def branchA (s : ℝ) : ℝ := s * Real.exp s / (Real.exp s - 1)

/-- Derivative ratio `R(s) = e^s (e^s - 1 - s) / (s e^s - e^s + 1)`. -/
noncomputable def derivRatioR (s : ℝ) : ℝ :=
  Real.exp s * (Real.exp s - 1 - s) / (s * Real.exp s - Real.exp s + 1)

/-- Combined branch sum `F_k(s) = k a(s) + (n - k) b(s)`. -/
noncomputable def sumBranch (n k : ℕ) (s : ℝ) : ℝ :=
  (k : ℝ) * branchA s + ((n - k : ℕ) : ℝ) * branchB s

private lemma exp_sub_one_pos {s : ℝ} (hs : 0 < s) : 0 < Real.exp s - 1 := by
  linarith [Real.add_one_lt_exp (ne_of_gt hs)]

private lemma exp_sub_one_sub_pos {s : ℝ} (hs : 0 < s) : 0 < Real.exp s - 1 - s := by
  linarith [Real.add_one_lt_exp (ne_of_gt hs)]

private lemma aux_h_pos {s : ℝ} (hs : 0 < s) : 0 < s * Real.exp s - Real.exp s + 1 := by
  let h : ℝ → ℝ := fun t => t * Real.exp t - Real.exp t + 1
  have hderiv : ∀ t, HasDerivAt h (t * Real.exp t) t := by
    intro t
    have h1 := ((hasDerivAt_id' t).fun_mul (Real.hasDerivAt_exp t)).fun_sub (Real.hasDerivAt_exp t)
    convert h1.add_const (1 : ℝ) using 1
    ring
  have hmono : StrictMonoOn h (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [(hderiv t).deriv]
        have ht0 : 0 < t := by simpa [interior_Ici] using ht
        exact mul_pos ht0 (Real.exp_pos t))
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs.le) hs
  simpa [h] using h0

private lemma branchB_pos {s : ℝ} (hs : 0 < s) : 0 < branchB s :=
  div_pos hs (exp_sub_one_pos hs)

private lemma branchB_lt_one {s : ℝ} (hs : 0 < s) : branchB s < 1 := by
  unfold branchB
  rw [div_lt_one (exp_sub_one_pos hs)]
  linarith [exp_sub_one_sub_pos hs]

private lemma one_lt_branchA {s : ℝ} (hs : 0 < s) : 1 < branchA s := by
  unfold branchA
  rw [one_lt_div (exp_sub_one_pos hs)]
  linarith [aux_h_pos hs]

private lemma branchA_add_branchB_gt_two {s : ℝ} (hs : 0 < s) :
    2 < branchA s + branchB s := by
  unfold branchA branchB
  have hden := exp_sub_one_pos hs
  rw [← add_div, lt_div_iff₀ hden]
  let q : ℝ → ℝ := fun t => t * Real.exp t + t - 2 * (Real.exp t - 1)
  have hderiv : ∀ t, HasDerivAt q (t * Real.exp t - Real.exp t + 1) t := by
    intro t
    have h1 := ((hasDerivAt_id' t).fun_mul (Real.hasDerivAt_exp t)).fun_add (hasDerivAt_id' t)
    have h2 := ((Real.hasDerivAt_exp t).sub_const (1 : ℝ)).const_mul 2
    convert h1.fun_sub h2 using 1
    ring
  have hmono : StrictMonoOn q (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [(hderiv t).deriv]
        have ht0 : 0 < t := by simpa [interior_Ici] using ht
        exact aux_h_pos ht0)
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs.le) hs
  simp only [q, zero_mul, add_zero, Real.exp_zero, sub_self, mul_zero] at h0
  linarith

private lemma derivRatioR_gt_one {s : ℝ} (hs : 0 < s) : 1 < derivRatioR s := by
  unfold derivRatioR
  rw [one_lt_div (aux_h_pos hs)]
  let r : ℝ → ℝ := fun t => Real.exp (2 * t) - 2 * t * Real.exp t - 1
  have hderiv : ∀ t, HasDerivAt r (2 * Real.exp t * (Real.exp t - 1 - t)) t := by
    intro t
    have he2 : HasDerivAt (fun x => Real.exp (2 * x)) (Real.exp (2 * t) * 2) t :=
      (by simpa using (hasDerivAt_id t).const_mul (2 : ℝ) : HasDerivAt (fun x => 2 * x) 2 t).exp
    have hte : HasDerivAt (fun x => 2 * x * Real.exp x)
        (2 * Real.exp t + 2 * t * Real.exp t) t := by
      have h1 : HasDerivAt (fun x => 2 * x) 2 t := by simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      convert h1.fun_mul (Real.hasDerivAt_exp t) using 1
    convert (he2.fun_sub hte).sub_const (1 : ℝ) using 1
    have h2t : Real.exp (2 * t) = Real.exp t * Real.exp t := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h2t]; ring
  have hmono : StrictMonoOn r (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [(hderiv t).deriv]
        have ht0 : 0 < t := by simpa [interior_Ici] using ht
        exact mul_pos (mul_pos two_pos (Real.exp_pos t)) (exp_sub_one_sub_pos ht0))
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs.le) hs
  have h2s : Real.exp (2 * s) = Real.exp s * Real.exp s := by
    rw [← Real.exp_add]; congr 1; ring
  simp only [r, mul_zero, Real.exp_zero, zero_mul, sub_zero, sub_self] at h0
  rw [h2s] at h0
  linarith

private lemma aux_g_pos {s : ℝ} (hs : 0 < s) :
    0 < (s - 2) * Real.exp (2 * s) + 4 * Real.exp s - s - 2 := by
  let g : ℝ → ℝ := fun t => (t - 2) * Real.exp (2 * t) + 4 * Real.exp t - t - 2
  let g1 : ℝ → ℝ := fun t => (2 * t - 3) * Real.exp (2 * t) + 4 * Real.exp t - 1
  have hg1_deriv : ∀ t, HasDerivAt g1 (4 * Real.exp t * (t * Real.exp t - Real.exp t + 1)) t := by
    intro t
    have hlin : HasDerivAt (fun x => 2 * x - 3) 2 t := by
      have h2x : HasDerivAt (fun x => 2 * x) 2 t := by simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      exact h2x.sub_const (3 : ℝ)
    have he2 : HasDerivAt (fun x => Real.exp (2 * x)) (Real.exp (2 * t) * 2) t :=
      (by simpa using (hasDerivAt_id t).const_mul (2 : ℝ) : HasDerivAt (fun x => 2 * x) 2 t).exp
    have h1 := hlin.fun_mul he2
    have h2 := (Real.hasDerivAt_exp t).const_mul 4
    convert (h1.fun_add h2).sub_const (1 : ℝ) using 1
    have h2t : Real.exp (2 * t) = Real.exp t * Real.exp t := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h2t]; ring
  have hg1_mono : StrictMonoOn g1 (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t _ => (hg1_deriv t).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [(hg1_deriv t).deriv]
        have ht0 : 0 < t := by simpa [interior_Ici] using ht
        exact mul_pos (mul_pos (by norm_num) (Real.exp_pos t)) (aux_h_pos ht0))
  have hg1_pos : ∀ t : ℝ, 0 < t → 0 < g1 t := by
    intro t ht
    have h0 := hg1_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht.le) ht
    have hg10 : g1 0 = 0 := by simp [g1]; ring
    linarith
  have hg_deriv : ∀ t, HasDerivAt g (g1 t) t := by
    intro t
    have hlin : HasDerivAt (fun x => x - 2) 1 t := (hasDerivAt_id' t).sub_const (2 : ℝ)
    have he2 : HasDerivAt (fun x => Real.exp (2 * x)) (Real.exp (2 * t) * 2) t :=
      (by simpa using (hasDerivAt_id' t).const_mul (2 : ℝ) : HasDerivAt (fun x => 2 * x) 2 t).exp
    have h1 := hlin.fun_mul he2
    have h2 := (Real.hasDerivAt_exp t).const_mul 4
    convert ((h1.fun_add h2).fun_sub (hasDerivAt_id' t)).sub_const (2 : ℝ) using 1
    change (2 * t - 3) * Real.exp (2 * t) + 4 * Real.exp t - 1 = _
    ring
  have hg_mono : StrictMonoOn g (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [(hg_deriv t).deriv]
        exact hg1_pos t (by simpa [interior_Ici] using ht))
  have h0 := hg_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs.le) hs
  have hg0 : g 0 = 0 := by simp [g]; ring
  linarith

/-- **Key Monotonicity Lemma:** `R(s) = e^s (e^s - 1 - s) / (s e^s - e^s + 1)` is strictly
    increasing on `(0, ∞)`. -/
lemma strictMonoOn_derivRatioR : StrictMonoOn derivRatioR (Set.Ioi 0) := by
  have hderiv : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivAt derivRatioR
        (Real.exp s * ((s - 2) * Real.exp (2 * s) + 4 * Real.exp s - s - 2) /
          (s * Real.exp s - Real.exp s + 1) ^ 2) s := by
    intro s hs
    have hnum : HasDerivAt (fun t => Real.exp t * (Real.exp t - 1 - t))
        (Real.exp s * (Real.exp s - 1 - s) + Real.exp s * (Real.exp s - 1)) s := by
      have h1 : HasDerivAt (fun t => Real.exp t - 1 - t) (Real.exp s - 1) s :=
        ((Real.hasDerivAt_exp s).sub_const (1 : ℝ)).fun_sub (hasDerivAt_id s)
      exact (Real.hasDerivAt_exp s).fun_mul h1
    have hden : HasDerivAt (fun t => t * Real.exp t - Real.exp t + 1) (s * Real.exp s) s := by
      have h1 : HasDerivAt (fun t => t * Real.exp t - Real.exp t) (s * Real.exp s) s := by
        convert ((hasDerivAt_id' s).fun_mul (Real.hasDerivAt_exp s)).fun_sub (Real.hasDerivAt_exp s) using 1
        ring
      exact h1.add_const (1 : ℝ)
    have hdiv : HasDerivAt derivRatioR
        (((Real.exp s * (Real.exp s - 1 - s) + Real.exp s * (Real.exp s - 1)) *
            (s * Real.exp s - Real.exp s + 1) -
          Real.exp s * (Real.exp s - 1 - s) * (s * Real.exp s)) /
          (s * Real.exp s - Real.exp s + 1) ^ 2) s :=
      hnum.fun_div hden (ne_of_gt (aux_h_pos hs))
    convert hdiv using 1
    have h2s : Real.exp (2 * s) = Real.exp s * Real.exp s := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h2s]
    have hne : (s * Real.exp s - Real.exp s + 1) ≠ 0 := ne_of_gt (aux_h_pos hs)
    field_simp [hne]
    ring
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun s hs => (hderiv s hs).continuousAt.continuousWithinAt) (fun s hs => ?_)
  have hs0 : 0 < s := by simpa [interior_Ioi] using hs
  rw [(hderiv s hs0).deriv]
  exact div_pos (mul_pos (Real.exp_pos s) (aux_g_pos hs0)) (pow_pos (aux_h_pos hs0) 2)

private lemma hasDerivAt_branchB {s : ℝ} (hs : 0 < s) :
    HasDerivAt branchB (-(s * Real.exp s - Real.exp s + 1) / (Real.exp s - 1) ^ 2) s := by
  have hden : HasDerivAt (fun t => Real.exp t - 1) (Real.exp s) s :=
    (Real.hasDerivAt_exp s).sub_const (1 : ℝ)
  have hdiv : HasDerivAt branchB
      ((1 * (Real.exp s - 1) - s * Real.exp s) / (Real.exp s - 1) ^ 2) s :=
    (hasDerivAt_id s).fun_div hden (ne_of_gt (exp_sub_one_pos hs))
  convert hdiv using 1
  have hne : Real.exp s - 1 ≠ 0 := ne_of_gt (exp_sub_one_pos hs)
  field_simp [hne]; ring

private lemma hasDerivAt_branchA {s : ℝ} (hs : 0 < s) :
    HasDerivAt branchA (Real.exp s * (Real.exp s - 1 - s) / (Real.exp s - 1) ^ 2) s := by
  have hnum : HasDerivAt (fun t => t * Real.exp t) (1 * Real.exp s + s * Real.exp s) s :=
    (hasDerivAt_id s).fun_mul (Real.hasDerivAt_exp s)
  have hden : HasDerivAt (fun t => Real.exp t - 1) (Real.exp s) s :=
    (Real.hasDerivAt_exp s).sub_const (1 : ℝ)
  have hdiv : HasDerivAt branchA
      (((1 * Real.exp s + s * Real.exp s) * (Real.exp s - 1) -
        s * Real.exp s * Real.exp s) / (Real.exp s - 1) ^ 2) s :=
    hnum.fun_div hden (ne_of_gt (exp_sub_one_pos hs))
  convert hdiv using 1
  have hne : Real.exp s - 1 ≠ 0 := ne_of_gt (exp_sub_one_pos hs)
  field_simp [hne]; ring

private lemma hasDerivAt_sumBranch (n k : ℕ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (sumBranch n k)
      ((s * Real.exp s - Real.exp s + 1) / (Real.exp s - 1) ^ 2 *
        ((k : ℝ) * derivRatioR s - ((n - k : ℕ) : ℝ))) s := by
  have hA := (hasDerivAt_branchA hs).const_mul (k : ℝ)
  have hB := (hasDerivAt_branchB hs).const_mul ((n - k : ℕ) : ℝ)
  have hadd : HasDerivAt (sumBranch n k)
      ((k : ℝ) * (Real.exp s * (Real.exp s - 1 - s) / (Real.exp s - 1) ^ 2) +
       ((n - k : ℕ) : ℝ) * (-(s * Real.exp s - Real.exp s + 1) / (Real.exp s - 1) ^ 2)) s :=
    hA.fun_add hB
  convert hadd using 1
  unfold derivRatioR
  have h1 : Real.exp s - 1 ≠ 0 := ne_of_gt (exp_sub_one_pos hs)
  have h2 : s * Real.exp s - Real.exp s + 1 ≠ 0 := ne_of_gt (aux_h_pos hs)
  have hcancel : (s * Real.exp s - Real.exp s + 1) *
      (Real.exp s * (Real.exp s - 1 - s) / (s * Real.exp s - Real.exp s + 1)) =
      Real.exp s * (Real.exp s - 1 - s) := mul_div_cancel₀ _ h2
  calc (s * Real.exp s - Real.exp s + 1) / (Real.exp s - 1) ^ 2 *
        ((k : ℝ) * (Real.exp s * (Real.exp s - 1 - s) / (s * Real.exp s - Real.exp s + 1)) -
          ((n - k : ℕ) : ℝ))
      = (k : ℝ) * ((s * Real.exp s - Real.exp s + 1) *
          (Real.exp s * (Real.exp s - 1 - s) / (s * Real.exp s - Real.exp s + 1))) /
          (Real.exp s - 1) ^ 2 +
        ((n - k : ℕ) : ℝ) * (-(s * Real.exp s - Real.exp s + 1) / (Real.exp s - 1) ^ 2) := by ring
    _ = (k : ℝ) * (Real.exp s * (Real.exp s - 1 - s) / (Real.exp s - 1) ^ 2) +
        ((n - k : ℕ) : ℝ) * (-(s * Real.exp s - Real.exp s + 1) / (Real.exp s - 1) ^ 2) := by
        rw [hcancel]; ring

private lemma strictMonoOn_branchA : StrictMonoOn branchA (Set.Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun s hs => (hasDerivAt_branchA hs).continuousAt.continuousWithinAt)
    (fun s hs => by
      have hs0 : 0 < s := by simpa [interior_Ioi] using hs
      rw [(hasDerivAt_branchA hs0).deriv]
      exact div_pos (mul_pos (Real.exp_pos s) (exp_sub_one_sub_pos hs0))
        (pow_pos (exp_sub_one_pos hs0) 2))

private lemma strictAntiOn_branchB : StrictAntiOn branchB (Set.Ioi 0) :=
  strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun s hs => (hasDerivAt_branchB hs).continuousAt.continuousWithinAt)
    (fun s hs => by
      have hs0 : 0 < s := by simpa [interior_Ioi] using hs
      rw [(hasDerivAt_branchB hs0).deriv]
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (aux_h_pos hs0))
        (pow_pos (exp_sub_one_pos hs0) 2))

/-! ### 3. Limit at `0⁺` and Surjectivity of `(branchB, branchA)` onto `x - log x = w > 1` -/

private lemma tendsto_branchB_zero :
    Tendsto branchB (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hd := Real.hasDerivAt_exp 0
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd
  have hslope : Tendsto (fun s : ℝ => (Real.exp s - 1) / s) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 fun x hx => ne_of_gt hx
    have h1 := hd.mono_left hsub
    simpa [smul_eq_mul, div_eq_inv_mul] using h1
  have hinv := hslope.inv₀ one_ne_zero
  simp only [inv_one] at hinv
  refine hinv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  unfold branchB
  rw [inv_div]

private lemma tendsto_branchA_zero :
    Tendsto branchA (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hexp : Tendsto Real.exp (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h0 : Tendsto Real.exp (𝓝 (0 : ℝ)) (𝓝 (Real.exp 0)) := Real.continuous_exp.continuousAt.tendsto
    rw [Real.exp_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hmul := tendsto_branchB_zero.mul hexp
  simp only [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s _
  unfold branchA branchB; ring

private lemma tendsto_sumBranch_zero (n k : ℕ) (hk : k ≤ n) :
    Tendsto (sumBranch n k) (𝓝[>] (0 : ℝ)) (𝓝 (n : ℝ)) := by
  have h1 := tendsto_branchA_zero.const_mul (k : ℝ)
  have h2 := tendsto_branchB_zero.const_mul ((n - k : ℕ) : ℝ)
  have hadd := h1.add h2
  have hsum : (k : ℝ) * 1 + ((n - k : ℕ) : ℝ) * 1 = (n : ℝ) := by
    rw [mul_one, mul_one, ← Nat.cast_add, Nat.add_sub_of_le hk]
  rw [hsum] at hadd
  exact hadd

/-- The convex function `φ(x) = x - log x` on `(0, ∞)`. -/
noncomputable def phiLog (x : ℝ) : ℝ := x - Real.log x

private lemma phiLog_ge_one {x : ℝ} (hx : 0 < x) : 1 ≤ phiLog x := by
  unfold phiLog
  have h := Real.log_le_sub_one_of_pos hx
  linarith

private lemma phiLog_eq_one_iff {x : ℝ} (hx : 0 < x) : phiLog x = 1 ↔ x = 1 := by
  constructor
  · intro h
    unfold phiLog at h
    have hlog : Real.log x = x - 1 := by linarith
    have hexp : x = Real.exp (x - 1) := by
      rw [← hlog, Real.exp_log hx]
    by_contra hne
    have hlt := Real.add_one_lt_exp (sub_ne_zero.mpr hne)
    linarith
  · intro h; subst h; simp [phiLog]

private lemma strictAntiOn_phiLog : StrictAntiOn phiLog (Set.Ioc 0 1) := by
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt phiLog (1 - x⁻¹) x := fun x hx =>
    (hasDerivAt_id x).sub (Real.hasDerivAt_log (ne_of_gt hx.1))
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1)
    (fun x hx => ((hasDerivAt_id x).sub (Real.hasDerivAt_log (ne_of_gt hx.1))).continuousAt.continuousWithinAt)
    (fun x hx => ?_)
  have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Ioc] using hx
  rw [(hderiv x hx').deriv]
  have : 1 < x⁻¹ := (one_lt_inv₀ hx'.1).mpr hx'.2
  linarith

private lemma strictMonoOn_phiLog : StrictMonoOn phiLog (Set.Ici 1) := by
  have hderiv : ∀ x ∈ Set.Ioi (1 : ℝ), HasDerivAt phiLog (1 - x⁻¹) x := fun x hx =>
    (hasDerivAt_id x).sub (Real.hasDerivAt_log (ne_of_gt (lt_trans zero_lt_one hx)))
  refine strictMonoOn_of_deriv_pos (convex_Ici 1)
    (fun x hx => ((hasDerivAt_id x).sub
      (Real.hasDerivAt_log (ne_of_gt (lt_of_lt_of_le zero_lt_one hx)))).continuousAt.continuousWithinAt)
    (fun x hx => ?_)
  have hx' : 1 < x := by simpa [interior_Ici] using hx
  rw [(hderiv x hx').deriv]
  have : x⁻¹ < 1 := (inv_lt_one_iff₀.mpr (Or.inr hx'))
  linarith

private lemma phiLog_branchA_eq_branchB {s : ℝ} (hs : 0 < s) :
    phiLog (branchA s) = phiLog (branchB s) := by
  have hB := branchB_pos hs
  have hA : branchA s = branchB s * Real.exp s := by unfold branchA branchB; ring
  have hsub : branchA s - branchB s = s := by
    unfold branchA branchB
    have hne : Real.exp s - 1 ≠ 0 := ne_of_gt (exp_sub_one_pos hs)
    field_simp [hne]
  unfold phiLog
  rw [hA, Real.log_mul (ne_of_gt hB) (ne_of_gt (Real.exp_pos s)), Real.log_exp]
  rw [← hA]
  linarith

private lemma exists_s_of_phiLog_gt_one {w : ℝ} (hw : 1 < w) :
    ∃! s : ℝ, 0 < s ∧ phiLog (branchA s) = w := by
  -- 1. Existence of unique x > 1 with phiLog x = w, then s > 0 with branchA s = x
  have hphi_cont : ContinuousOn phiLog (Set.Ici 1) := fun x hx =>
    ((hasDerivAt_id x).sub
      (Real.hasDerivAt_log (ne_of_gt (lt_of_lt_of_le zero_lt_one hx)))).continuousAt.continuousWithinAt
  have hbig : w ≤ phiLog (2 * w + 2) := by
    unfold phiLog
    have hpos : 0 < 2 * w + 2 := by linarith
    have hlog : Real.log (2 * w + 2) ≤ (2 * w + 2) / 2 := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < (2 * w + 2) / 2 by linarith)
      have h2 : Real.log ((2 * w + 2) / 2) = Real.log (2 * w + 2) - Real.log 2 :=
        Real.log_div (ne_of_gt hpos) two_ne_zero
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
      linarith
    linarith
  have h1_le_big : (1 : ℝ) ≤ 2 * w + 2 := by linarith
  have hphi1 : phiLog 1 = 1 := by simp [phiLog]
  have hmem_phi : w ∈ Set.Icc (phiLog 1) (phiLog (2 * w + 2)) := ⟨by linarith, hbig⟩
  obtain ⟨x, hxIcc, hx_eq⟩ := intermediate_value_Icc h1_le_big
    (hphi_cont.mono (Set.Icc_subset_Ici_self)) hmem_phi
  have hx_gt1 : 1 < x := by
    rcases eq_or_lt_of_le hxIcc.1 with rfl | hlt
    · rw [hphi1] at hx_eq; linarith
    · exact hlt
  -- Now find s > 0 with branchA s = x
  have hsmall : ∃ s0 > 0, branchA s0 < x := by
    have hmem : Set.Iio x ∈ 𝓝 (1 : ℝ) := Iio_mem_nhds hx_gt1
    have hev := tendsto_branchA_zero.eventually hmem
    rw [Filter.Eventually, mem_nhdsWithin_iff_exists_mem_nhds_inter] at hev
    obtain ⟨U, hU, hsub⟩ := hev
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨ε / 2, half_pos hε, ?_⟩
    have hball_mem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      linarith
    exact hsub ⟨hball hball_mem, half_pos hε⟩
  obtain ⟨s0, hs0_pos, hs0_lt⟩ := hsmall
  have hs_big : x < branchA (max s0 x + 1) := by
    set s1 := max s0 x + 1
    have hs1_pos : 0 < s1 := by positivity
    have hgt : s1 < branchA s1 := by
      unfold branchA
      rw [lt_div_iff₀ (exp_sub_one_pos hs1_pos)]
      nlinarith
    have hx_lt_s1 : x < s1 := lt_of_le_of_lt (le_max_right s0 x) (lt_add_one _)
    exact lt_trans hx_lt_s1 hgt
  set s1 := max s0 x + 1
  have hs0_le_s1 : s0 ≤ s1 := le_trans (le_max_left s0 x) (le_of_lt (lt_add_one _))
  have hA_cont : ContinuousOn branchA (Set.Icc s0 s1) := fun s hs =>
    (hasDerivAt_branchA (lt_of_lt_of_le hs0_pos hs.1)).continuousAt.continuousWithinAt
  obtain ⟨s, hsIcc, hs_eq⟩ := intermediate_value_Icc hs0_le_s1 hA_cont ⟨hs0_lt.le, hs_big.le⟩
  have hs_pos : 0 < s := lt_of_lt_of_le hs0_pos hsIcc.1
  refine ⟨s, ⟨hs_pos, by rw [hs_eq, hx_eq]⟩, ?_⟩
  intro s' ⟨hs'_pos, hs'_eq⟩
  have hcomp_mono : StrictMonoOn (fun t => phiLog (branchA t)) (Set.Ioi 0) :=
    fun t1 ht1 t2 ht2 hlt =>
      strictMonoOn_phiLog (one_lt_branchA ht1).le (one_lt_branchA ht2).le
        (strictMonoOn_branchA ht1 ht2 hlt)
  exact hcomp_mono.injOn hs'_pos hs_pos (by rw [hs'_eq, hs_eq, hx_eq])

/-! ### 4. Root Counts for `sumBranch n k s = d` -/

private lemma sumBranch_roots_le_one_of_k0 {n : ℕ} (hn : 1 ≤ n) (d : ℝ)
    (T : Finset ℝ) (hT : ∀ s ∈ T, 0 < s ∧ sumBranch n 0 s = d) :
    (d ≥ (n : ℝ) → T.card = 0) ∧ T.card ≤ 1 := by
  have hanti : StrictAntiOn (sumBranch n 0) (Set.Ioi 0) := by
    intro s1 hs1 s2 hs2 hlt
    simp only [sumBranch, Nat.cast_zero, zero_mul, zero_add, Nat.sub_zero]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    exact mul_lt_mul_of_pos_left (strictAntiOn_branchB hs1 hs2 hlt) hn_pos
  have hle1 : T.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro s1 hs1 s2 hs2
    exact hanti.injOn (hT s1 hs1).1 (hT s2 hs2).1 (by rw [(hT s1 hs1).2, (hT s2 hs2).2])
  refine ⟨fun hd => ?_, hle1⟩
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro s hs
  obtain ⟨hs_pos, hseq⟩ := hT s hs
  simp only [sumBranch, Nat.cast_zero, zero_mul, zero_add, Nat.sub_zero] at hseq
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlt : (n : ℝ) * branchB s < (n : ℝ) := by
    have := mul_lt_mul_of_pos_left (branchB_lt_one hs_pos) hn_pos
    linarith
  linarith

private lemma sumBranch_roots_ge_half {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) (hge : n ≤ 2 * k) (d : ℝ)
    (T : Finset ℝ) (hT : ∀ s ∈ T, 0 < s ∧ sumBranch n k s = d) :
    (d ≤ (n : ℝ) → T.card = 0) ∧ T.card ≤ 1 := by
  have hmono : StrictMonoOn (sumBranch n k) (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun s hs => (hasDerivAt_sumBranch n k hs).continuousAt.continuousWithinAt) (fun s hs => ?_)
    have hs0 : 0 < s := by simpa [interior_Ioi] using hs
    rw [(hasDerivAt_sumBranch n k hs0).deriv]
    have hfac : 0 < (s * Real.exp s - Real.exp s + 1) / (Real.exp s - 1) ^ 2 :=
      div_pos (aux_h_pos hs0) (pow_pos (exp_sub_one_pos hs0) 2)
    have hR := derivRatioR_gt_one hs0
    have hnk : ((n - k : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : n - k ≤ k)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      have : 0 < k := by omega
      exact_mod_cast this
    have hdiff : 0 < (k : ℝ) * derivRatioR s - ((n - k : ℕ) : ℝ) := by nlinarith
    exact mul_pos hfac hdiff
  have hle1 : T.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro s1 hs1 s2 hs2
    exact hmono.injOn (hT s1 hs1).1 (hT s2 hs2).1 (by rw [(hT s1 hs1).2, (hT s2 hs2).2])
  refine ⟨fun hd => ?_, hle1⟩
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro s hs
  obtain ⟨hs_pos, hseq⟩ := hT s hs
  have hgt : (n : ℝ) < sumBranch n k s := by
    unfold sumBranch
    have hA := one_lt_branchA hs_pos
    have hB := branchB_lt_one hs_pos
    have hAB := branchA_add_branchB_gt_two hs_pos
    have hnk : ((n - k : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : n - k ≤ k)
    have hsum_cast : (k : ℝ) + ((n - k : ℕ) : ℝ) = (n : ℝ) := by
      rw [← Nat.cast_add, Nat.add_sub_of_le hk]
    have hnn_nk : (0 : ℝ) ≤ ((n - k : ℕ) : ℝ) := Nat.cast_nonneg _
    have hpos_k : (0 : ℝ) < (k : ℝ) := by
      have : 0 < k := by omega
      exact_mod_cast this
    have h1 : (n : ℝ) * (branchA s + branchB s) / 2 < (k : ℝ) * branchA s + ((n - k : ℕ) : ℝ) * branchB s ∨
        (n : ℝ) * (branchA s + branchB s) / 2 = (k : ℝ) * branchA s + ((n - k : ℕ) : ℝ) * branchB s := by
      have hdiff : (k : ℝ) * branchA s + ((n - k : ℕ) : ℝ) * branchB s -
          (n : ℝ) * (branchA s + branchB s) / 2 =
          ((k : ℝ) - ((n - k : ℕ) : ℝ)) / 2 * (branchA s - branchB s) := by
        rw [← hsum_cast]; ring
      have hnn : 0 ≤ ((k : ℝ) - ((n - k : ℕ) : ℝ)) / 2 * (branchA s - branchB s) :=
        mul_nonneg (by linarith) (by linarith)
      rcases eq_or_lt_of_le hnn with h0 | hpos
      · right; linarith
      · left; linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have h2 : (n : ℝ) < (n : ℝ) * (branchA s + branchB s) / 2 := by nlinarith
    rcases h1 with h1 | h1 <;> linarith
  linarith

private lemma sumBranch_roots_lt_half {n k : ℕ} (hk1 : 1 ≤ k) (h2k : 2 * k < n) (d : ℝ)
    (T : Finset ℝ) (hT : ∀ s ∈ T, 0 < s ∧ sumBranch n k s = d) :
    T.card ≤ 2 ∧ (d ≥ (n : ℝ) → T.card ≤ 1) := by
  have hk_le : k ≤ n := by omega
  have hderiv_zero_unique : ∀ c1 c2 : ℝ, 0 < c1 → 0 < c2 →
      ((k : ℝ) * derivRatioR c1 - ((n - k : ℕ) : ℝ)) = 0 →
      ((k : ℝ) * derivRatioR c2 - ((n - k : ℕ) : ℝ)) = 0 → c1 = c2 := by
    intro c1 c2 hc1 hc2 h1 h2
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hR : derivRatioR c1 = derivRatioR c2 := by
      have : (k : ℝ) * derivRatioR c1 = (k : ℝ) * derivRatioR c2 := by linarith
      exact mul_left_cancel₀ hk_ne this
    exact strictMonoOn_derivRatioR.injOn hc1 hc2 hR
  -- Any two distinct roots s1 < s2 force a critical point c ∈ (s1, s2)
  have hrolle : ∀ s1 s2 : ℝ, 0 < s1 → s1 < s2 →
      sumBranch n k s1 = d → sumBranch n k s2 = d →
      ∃ c ∈ Set.Ioo s1 s2, (k : ℝ) * derivRatioR c - ((n - k : ℕ) : ℝ) = 0 := by
    intro s1 s2 hs1 hlt h1 h2
    have hcont : ContinuousOn (sumBranch n k) (Set.Icc s1 s2) := fun s hs =>
      (hasDerivAt_sumBranch n k (lt_of_lt_of_le hs1 hs.1)).continuousAt.continuousWithinAt
    obtain ⟨c, hcIoo, hcd⟩ := exists_hasDerivAt_eq_zero hlt hcont (by rw [h1, h2])
      (fun s hs => hasDerivAt_sumBranch n k (lt_trans hs1 hs.1))
    have hc_pos : 0 < c := lt_trans hs1 hcIoo.1
    have hfac_ne : (c * Real.exp c - Real.exp c + 1) / (Real.exp c - 1) ^ 2 ≠ 0 :=
      ne_of_gt (div_pos (aux_h_pos hc_pos) (pow_pos (exp_sub_one_pos hc_pos) 2))
    exact ⟨c, hcIoo, (mul_eq_zero.mp hcd).resolve_left hfac_ne⟩
  constructor
  · -- At most 2 roots
    by_contra hgt
    push Not at hgt
    have h3 : 3 ≤ T.card := hgt
    obtain ⟨s1, hs1, s2, hs2, s3, hs3, h12, h13, h23⟩ :
        ∃ s1 ∈ T, ∃ s2 ∈ T, ∃ s3 ∈ T, s1 < s2 ∧ s2 < s3 ∧ s1 < s3 := by
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      let a := T.min' hne
      have ha : a ∈ T := Finset.min'_mem T hne
      let T1 := T.erase a
      have hT1_card : 2 ≤ T1.card := by rw [Finset.card_erase_of_mem ha]; omega
      have hT1_ne : T1.Nonempty := Finset.card_pos.mp (by omega)
      let b := T1.min' hT1_ne
      have hb1 : b ∈ T1 := Finset.min'_mem T1 hT1_ne
      have hb : b ∈ T := Finset.erase_subset a T hb1
      have hab : a < b := lt_of_le_of_ne (Finset.min'_le T b hb) (Finset.mem_erase.mp hb1).1.symm
      let T2 := T1.erase b
      have hT2_card : 1 ≤ T2.card := by rw [Finset.card_erase_of_mem hb1]; omega
      obtain ⟨c, hc2⟩ := Finset.card_pos.mp (by omega : 0 < T2.card)
      have hc1 : c ∈ T1 := Finset.erase_subset b T1 hc2
      have hc : c ∈ T := Finset.erase_subset a T hc1
      have hbc : b < c := lt_of_le_of_ne (Finset.min'_le T1 c hc1) (Finset.mem_erase.mp hc2).1.symm
      exact ⟨a, ha, b, hb, c, hc, hab, hbc, lt_trans hab hbc⟩
    obtain ⟨c1, hc1, hzc1⟩ := hrolle s1 s2 (hT s1 hs1).1 h12 (hT s1 hs1).2 (hT s2 hs2).2
    obtain ⟨c2, hc2, hzc2⟩ := hrolle s2 s3 (hT s2 hs2).1 h13 (hT s2 hs2).2 (hT s3 hs3).2
    have heq := hderiv_zero_unique c1 c2 (lt_trans (hT s1 hs1).1 hc1.1)
      (lt_trans (hT s2 hs2).1 hc2.1) hzc1 hzc2
    linarith [hc1.2, hc2.1]
  · -- If d ≥ n, at most 1 root!
    intro hd
    rw [Finset.card_le_one]
    intro s1 hs1 s2 hs2
    by_contra hne
    wlog hlt : s1 < s2 generalizing s1 s2
    · exact this s2 hs2 s1 hs1 (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
    obtain ⟨c, hcIoo, hzc⟩ := hrolle s1 s2 (hT s1 hs1).1 hlt (hT s1 hs1).2 (hT s2 hs2).2
    have hs1_pos : 0 < s1 := (hT s1 hs1).1
    have hc_pos : 0 < c := lt_trans hs1_pos hcIoo.1
    -- For all t ∈ (0, s1], t < c so R(t) < R(c), hence F_k'(t) < 0, so F_k is strictly decreasing on (0, s1]!
    have hanti : StrictAntiOn (sumBranch n k) (Set.Ioc 0 s1) := by
      refine strictAntiOn_of_deriv_neg (convex_Ioc 0 s1)
        (fun s hs => (hasDerivAt_sumBranch n k hs.1).continuousAt.continuousWithinAt) (fun s hs => ?_)
      have hs' : s ∈ Set.Ioo 0 s1 := by simpa [interior_Ioc] using hs
      rw [(hasDerivAt_sumBranch n k hs'.1).deriv]
      have hRlt : derivRatioR s < derivRatioR c :=
        strictMonoOn_derivRatioR hs'.1 hc_pos (lt_trans hs'.2 hcIoo.1)
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have hneg : (k : ℝ) * derivRatioR s - ((n - k : ℕ) : ℝ) < 0 := by nlinarith
      exact mul_neg_of_pos_of_neg
        (div_pos (aux_h_pos hs'.1) (pow_pos (exp_sub_one_pos hs'.1) 2)) hneg
    -- Pick midpoint s1 / 2 ∈ (0, s1): F_k(s1 / 2) > F_k(s1) = d ≥ n
    have hmid_gt : d < sumBranch n k (s1 / 2) := by
      rw [← (hT s1 hs1).2]
      exact hanti ⟨half_pos hs1_pos, half_le_self hs1_pos.le⟩ ⟨hs1_pos, le_rfl⟩ (half_lt_self hs1_pos)
    -- Yet for all t ∈ (0, s1 / 2), F_k(t) > F_k(s1 / 2) > d ≥ n, contradicting F_k(t) → n as t → 0⁺!
    have hge_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), sumBranch n k (s1 / 2) ≤ sumBranch n k t := by
      filter_upwards [Ioo_mem_nhdsGT (half_pos hs1_pos)] with t ht
      exact (hanti ⟨ht.1, le_trans ht.2.le (half_le_self hs1_pos.le)⟩
        ⟨half_pos hs1_pos, half_le_self hs1_pos.le⟩ ht.2).le
    have hlim_ge : sumBranch n k (s1 / 2) ≤ (n : ℝ) :=
      ge_of_tendsto (tendsto_sumBranch_zero n k hk_le) hge_ev
    linarith

/-! ### 5. Main Theorem: Exact Sharp Bound `#QRE(d I_n, d I_n) ≤ 2^n - 1` -/

private lemma sum_twice_choose_lt_half (n : ℕ) :
    2 * ∑ _T ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun T => 1 ≤ T.card ∧ 2 * T.card < n),
      (1 : ℕ) ≤ 2 ^ n - 2 := by
  let A := (Finset.univ : Finset (Fin n)).powerset.filter (fun T => 1 ≤ T.card ∧ 2 * T.card < n)
  let B := A.image (fun T : Finset (Fin n) => Finset.univ \ T)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro _T hTA hTB
    obtain ⟨U, hUA, rfl⟩ := Finset.mem_image.mp hTB
    have hTcard := (Finset.mem_filter.mp hTA).2.2
    have hUcard := (Finset.mem_filter.mp hUA).2.2
    have hsdiff : (Finset.univ \ U).card = n - U.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin]
    omega
  have hBcard : B.card = A.card := by
    apply Finset.card_image_of_injective
    intro U V hUV
    dsimp only at hUV
    have h1 : Finset.univ \ (Finset.univ \ U) = U := by
      ext x; simp
    have h2 : Finset.univ \ (Finset.univ \ V) = V := by
      ext x; simp
    rw [← h1, ← h2, hUV]
  let P := ((Finset.univ : Finset (Fin n)).powerset.erase ∅).erase Finset.univ
  have hsub : A ∪ B ⊆ P := by
    intro T hT
    rcases Finset.mem_union.mp hT with hTA | hTB
    · have hcard := (Finset.mem_filter.mp hTA).2
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_powerset.mpr (Finset.subset_univ T)⟩⟩
      · intro heq; subst heq; simp at hcard; omega
      · intro heq; subst heq; simp at hcard
    · obtain ⟨U, hUA, rfl⟩ := Finset.mem_image.mp hTB
      have hcard := (Finset.mem_filter.mp hUA).2
      have hsdiff : (Finset.univ \ U).card = n - U.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin]
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_powerset.mpr (Finset.subset_univ _)⟩⟩
      · intro heq
        have hc := congrArg Finset.card heq
        rw [hsdiff, Finset.card_univ, Fintype.card_fin] at hc
        omega
      · intro heq
        have hc := congrArg Finset.card heq
        rw [hsdiff, Finset.card_empty] at hc
        omega
  have hPcard : P.card ≤ 2 ^ n - 2 := by
    by_cases hn0 : n = 0
    · subst hn0; simp [P]
    · have hne : (Finset.univ : Finset (Fin n)) ≠ ∅ := by
        intro h; have := congrArg Finset.card h; simp [hn0] at this
      have h1 : Finset.univ ∈ (Finset.univ : Finset (Fin n)).powerset.erase ∅ :=
        Finset.mem_erase.mpr ⟨hne, Finset.mem_powerset.mpr (Finset.subset_univ _)⟩
      have h2 : (∅ : Finset (Fin n)) ∈ (Finset.univ : Finset (Fin n)).powerset :=
        Finset.mem_powerset.mpr (Finset.empty_subset _)
      simp only [P, Finset.card_erase_of_mem h1, Finset.card_erase_of_mem h2,
        Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
      omega
  have hcard_union : (A ∪ B).card = 2 * A.card := by
    rw [Finset.card_union_of_disjoint hdisj, hBcard]; omega
  have hle := Finset.card_le_card hsub
  change 2 * ∑ T ∈ A, (1 : ℕ) ≤ 2 ^ n - 2
  simp only [Finset.sum_const, smul_eq_mul, mul_one]
  omega

/-- **Theorem (Exact Sharp Bound for Positive Identity Coordination Games).**
    For every `n ≥ 1`, every `d ≥ 0`, and every `lam ≥ 0`, any finite set of Logit QREs
    of `A = B = d • I_n` has cardinality at most `2^n - 1`. -/
theorem pos_diag_qre_le_2pow_n_minus_1 {n : ℕ} (hn : 1 ≤ n)
    (d lam : ℝ) (hd : 0 ≤ d) (hlam : 0 ≤ lam)
    (S : Finset ((Fin n → ℝ) × (Fin n → ℝ)))
    (hS : ∀ pq ∈ S, IsLogitQRE (posDiagMat n d) (posDiagMat n d) lam pq.1 pq.2) :
    S.card ≤ 2 ^ n - 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set c : ℝ := lam * d
  have hc_nn : 0 ≤ c := mul_nonneg hlam hd
  -- Absorb lam into c = lam * d
  have hS_c : ∀ pq ∈ S, pq.1 = pq.2 ∧ pq.1 = softmax (fun i => c * pq.1 i) := by
    intro pq hpq
    have hsym := pos_diag_qre_symmetric d lam hd hlam pq.1 pq.2 (hS pq hpq)
    refine ⟨hsym, ?_⟩
    have hp := (hS pq hpq).1
    rw [← hsym] at hp
    convert hp using 2
    ext i
    simp [Pi.smul_apply, smul_eq_mul, posDiagMat_mulVec, c, mul_assoc]
  -- Case c = 0: unique uniform QRE
  rcases eq_or_lt_of_le hc_nn with hc0 | hc_pos
  · have hle1 : S.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      have hx' := hS_c x hx
      have hy' := hS_c y hy
      have hp_eq : x.1 = y.1 := by rw [hx'.2, hy'.2, ← hc0]; simp
      exact Prod.ext hp_eq (by rw [← hx'.1, ← hy'.1, hp_eq])
    have hpow : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega
  -- Case c > 0: every QRE has constant phiLog (c * p i) = w ≥ 1
  let wOf : (Fin n → ℝ) × (Fin n → ℝ) → ℝ :=
    fun pq => Real.log (∑ j : Fin n, Real.exp (c * pq.1 j)) - Real.log c
  have hphi_eq : ∀ pq ∈ S, ∀ i : Fin n, phiLog (c * pq.1 i) = wOf pq := by
    intro pq hpq i
    have hp := (hS_c pq hpq).2
    have hpi_pos : 0 < pq.1 i := hp ▸ softmax_pos _ i
    unfold phiLog wOf
    have hlog := log_softmax (fun j => c * pq.1 j) i
    rw [← hp] at hlog
    rw [Real.log_mul (ne_of_gt hc_pos) (ne_of_gt hpi_pos), hlog]
    ring
  have hw_ge1 : ∀ pq ∈ S, 1 ≤ wOf pq := by
    intro pq hpq
    have hp := (hS_c pq hpq).2
    have hpos : 0 < c * pq.1 ⟨0, hn⟩ := mul_pos hc_pos (hp ▸ softmax_pos _ _)
    rw [← hphi_eq pq hpq ⟨0, hn⟩]
    exact phiLog_ge_one hpos
  -- Split S into S_eq1 (wOf = 1) and S_gt1 (wOf > 1)
  let S1 := S.filter (fun pq => wOf pq = 1)
  let S2 := S.filter (fun pq => 1 < wOf pq)
  have hS_split : S.card = S1.card + S2.card := by
    have hunion : S = S1 ∪ S2 := by
      ext pq
      simp only [S1, S2, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hpq
        rcases eq_or_lt_of_le (hw_ge1 pq hpq) with h1 | hgt
        · exact Or.inl ⟨hpq, h1.symm⟩
        · exact Or.inr ⟨hpq, hgt⟩
      · rintro (⟨hpq, _⟩ | ⟨hpq, _⟩) <;> exact hpq
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro pq h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      linarith
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  -- S1 has card ≤ 1, and card = 0 if c ≠ n
  have hS1_bound : (c ≠ (n : ℝ) → S1.card = 0) ∧ S1.card ≤ 1 := by
    have hall1 : ∀ pq ∈ S1, ∀ i : Fin n, pq.1 i = 1 / c := by
      intro pq hpq i
      have hpqS := (Finset.mem_filter.mp hpq).1
      have hw1 := (Finset.mem_filter.mp hpq).2
      have hpos : 0 < c * pq.1 i := mul_pos hc_pos ((hS_c pq hpqS).2 ▸ softmax_pos _ _)
      have h1 : c * pq.1 i = 1 := (phiLog_eq_one_iff hpos).mp (by rw [hphi_eq pq hpqS i, hw1])
      rw [eq_div_iff (ne_of_gt hc_pos)]; linarith
    refine ⟨fun hne => ?_, ?_⟩
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro pq hpq
      have hpqS := (Finset.mem_filter.mp hpq).1
      have hsum : ∑ i : Fin n, pq.1 i = 1 := (hS_c pq hpqS).2 ▸ softmax_sum_one _
      have hsum' : ∑ i : Fin n, pq.1 i = (n : ℝ) / c := by
        calc ∑ i : Fin n, pq.1 i = ∑ _i : Fin n, (1 / c) :=
              Finset.sum_congr rfl fun i _ => hall1 pq hpq i
          _ = (n : ℝ) / c := by simp [div_eq_mul_inv]
      have hcn : (n : ℝ) / c = 1 := by linarith
      have : c = (n : ℝ) := by
        have := (div_eq_iff (ne_of_gt hc_pos)).mp hcn; linarith
      exact hne this
    · rw [Finset.card_le_one]
      intro x hx y hy
      have hxS := (Finset.mem_filter.mp hx).1
      have hyS := (Finset.mem_filter.mp hy).1
      have hp_eq : x.1 = y.1 := by ext i; rw [hall1 x hx i, hall1 y hy i]
      exact Prod.ext hp_eq (by rw [← (hS_c x hxS).1, ← (hS_c y hyS).1, hp_eq])
  -- Partition S2 by support T(pq) = {i | 1 < c * pq.1 i} ⊆ Finset.univ
  let maskOf : (Fin n → ℝ) × (Fin n → ℝ) → Finset (Fin n) :=
    fun pq => Finset.univ.filter (fun i : Fin n => 1 < c * pq.1 i)
  let fiber : Finset (Fin n) → Finset ((Fin n → ℝ) × (Fin n → ℝ)) :=
    fun T => S2.filter (fun pq => maskOf pq = T)
  have hS2_sum : S2.card = ∑ T ∈ (Finset.univ : Finset (Fin n)).powerset, (fiber T).card := by
    have h := Finset.card_eq_sum_card_fiberwise
      (f := maskOf) (s := S2) (t := (Finset.univ : Finset (Fin n)).powerset)
      (fun pq _ => Finset.mem_powerset.mpr (Finset.subset_univ _))
    exact h
  -- For each fiber T, inject fiber T into positive roots of sumBranch n T.card s = c
  have hfiber_roots : ∀ T : Finset (Fin n),
      ∃ R : Finset ℝ, R.card = (fiber T).card ∧
        ∀ s ∈ R, 0 < s ∧ sumBranch n T.card s = c := by
    intro T
    -- Define sOf on S2 via Classical.choose of exists_s_of_phiLog_gt_one
    let sOf : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun pq =>
      if h : 1 < wOf pq then (exists_s_of_phiLog_gt_one h).choose else 1
    have hsOf_spec : ∀ pq ∈ fiber T,
        0 < sOf pq ∧ phiLog (branchA (sOf pq)) = wOf pq ∧
        (∀ i : Fin n, c * pq.1 i = if i ∈ T then branchA (sOf pq) else branchB (sOf pq)) ∧
        sumBranch n T.card (sOf pq) = c := by
      intro pq hpq
      have hpq2 := (Finset.mem_filter.mp hpq).1
      have hmask := (Finset.mem_filter.mp hpq).2
      have hpqS := (Finset.mem_filter.mp hpq2).1
      have hw : 1 < wOf pq := (Finset.mem_filter.mp hpq2).2
      have hs_prop := (exists_s_of_phiLog_gt_one hw).choose_spec.1
      have hs_pos : 0 < sOf pq := by simp only [sOf, hw, ↓reduceDIte]; exact hs_prop.1
      have hs_phi : phiLog (branchA (sOf pq)) = wOf pq := by simp only [sOf, hw, ↓reduceDIte]; exact hs_prop.2
      have hcoord : ∀ i : Fin n, c * pq.1 i = if i ∈ T then branchA (sOf pq) else branchB (sOf pq) := by
        intro i
        have hpos : 0 < c * pq.1 i := mul_pos hc_pos ((hS_c pq hpqS).2 ▸ softmax_pos _ _)
        have hphi_i : phiLog (c * pq.1 i) = wOf pq := hphi_eq pq hpqS i
        have hne1 : c * pq.1 i ≠ 1 := by
          intro h1; rw [h1] at hphi_i; simp [phiLog] at hphi_i; linarith
        by_cases hiT : i ∈ T
        · simp only [hiT, ↓reduceIte]
          have hgt1 : 1 < c * pq.1 i := by
            rw [← hmask] at hiT; exact (Finset.mem_filter.mp hiT).2
          exact strictMonoOn_phiLog.injOn hgt1.le (one_lt_branchA hs_pos).le (by rw [hphi_i, hs_phi])
        · simp only [hiT, ↓reduceIte]
          have hlt1 : c * pq.1 i < 1 := by
            have hnot : ¬ (1 < c * pq.1 i) := by
              intro hgt; apply hiT; rw [← hmask]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩
            exact lt_of_le_of_ne (le_of_not_gt hnot) hne1
          exact strictAntiOn_phiLog.injOn ⟨hpos, hlt1.le⟩ ⟨branchB_pos hs_pos, (branchB_lt_one hs_pos).le⟩
            (by rw [hphi_i, ← phiLog_branchA_eq_branchB hs_pos, hs_phi])
      have hsum_eq : sumBranch n T.card (sOf pq) = c := by
        have hsum_p : ∑ i : Fin n, pq.1 i = 1 := (hS_c pq hpqS).2 ▸ softmax_sum_one _
        have hsum_c : ∑ i : Fin n, c * pq.1 i = c := by rw [← Finset.mul_sum, hsum_p, mul_one]
        rw [← hsum_c]
        calc sumBranch n T.card (sOf pq)
            = (T.card : ℝ) * branchA (sOf pq) + ((Finset.univ \ T).card : ℝ) * branchB (sOf pq) := by
              unfold sumBranch
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin]
          _ = (∑ _i ∈ T, branchA (sOf pq)) + (∑ _i ∈ Finset.univ \ T, branchB (sOf pq)) := by
              simp [nsmul_eq_mul]
          _ = (∑ i ∈ T, c * pq.1 i) + (∑ i ∈ Finset.univ \ T, c * pq.1 i) := by
              congr 1
              · refine Finset.sum_congr rfl fun i hi => by rw [hcoord i]; simp [hi]
              · refine Finset.sum_congr rfl fun i hi => by
                  rw [hcoord i]; simp [(Finset.mem_sdiff.mp hi).2]
          _ = ∑ i : Fin n, c * pq.1 i := Finset.sum_add_sum_compl T _
      exact ⟨hs_pos, hs_phi, hcoord, hsum_eq⟩
    have hinj : Set.InjOn sOf ↑(fiber T) := by
      intro x hx y hy hxy
      have hx' := hsOf_spec x hx
      have hy' := hsOf_spec y hy
      have hxS := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
      have hyS := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1
      have hp_eq : x.1 = y.1 := by
        ext i
        have h1 := hx'.2.2.1 i
        have h2 := hy'.2.2.1 i
        rw [hxy] at h1
        exact mul_left_cancel₀ (ne_of_gt hc_pos) (h1.trans h2.symm)
      exact Prod.ext hp_eq (by rw [← (hS_c x hxS).1, ← (hS_c y hyS).1, hp_eq])
    refine ⟨(fiber T).image sOf, Finset.card_image_of_injOn hinj, fun s hs => ?_⟩
    obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨(hsOf_spec pq hpq).1, (hsOf_spec pq hpq).2.2.2⟩
  -- Now bound S1.card + S2.card ≤ 2^n - 1 in all 3 cases: c > n, c = n, 0 < c < n
  have hpow_card : ((Finset.univ : Finset (Fin n)).powerset).card = 2 ^ n := by
    rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
  rcases lt_trichotomy c (n : ℝ) with hlt | heq | hgt
  · -- Case 0 < c < n: S1 = 0, fiber(∅) ≤ 1, fiber(2k ≥ n) = 0, fiber(1 ≤ k < n/2) ≤ 2
    have hS1_0 : S1.card = 0 := hS1_bound.1 (ne_of_lt hlt)
    let U := (Finset.univ : Finset (Fin n)).powerset
    let U_lt := U.filter (fun T => 1 ≤ T.card ∧ 2 * T.card < n)
    have hsum_le : ∑ T ∈ U, (fiber T).card ≤ 1 + ∑ T ∈ U_lt, 2 := by
      have hterm : ∀ T ∈ U, (fiber T).card ≤
          (if T = ∅ then 1 else 0) + (if 1 ≤ T.card ∧ 2 * T.card < n then 2 else 0) := by
        intro T _
        obtain ⟨R, hRcard, hR⟩ := hfiber_roots T
        rw [← hRcard]
        by_cases hT0 : T = ∅
        · subst hT0
          simp only [Finset.card_empty, Nat.not_le_of_lt zero_lt_one, false_and, ↓reduceIte, add_zero]
          exact (sumBranch_roots_le_one_of_k0 hn c R hR).2
        · have hk1 : 1 ≤ T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT0)
          have hk_le : T.card ≤ n := by
            calc T.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ T
              _ = n := Fintype.card_fin n
          by_cases h2k : 2 * T.card < n
          · simp only [hT0, ↓reduceIte, hk1, h2k, and_self, zero_add]
            exact (sumBranch_roots_lt_half hk1 h2k c R hR).1
          · simp only [hT0, ↓reduceIte, h2k, and_false, add_zero]
            have h0 := (sumBranch_roots_ge_half hn hk_le (by omega) c R hR).1 hlt.le
            omega
      calc ∑ T ∈ U, (fiber T).card
          ≤ ∑ T ∈ U, ((if T = ∅ then 1 else 0) + (if 1 ≤ T.card ∧ 2 * T.card < n then 2 else 0)) :=
            Finset.sum_le_sum hterm
        _ = (∑ T ∈ U, if T = ∅ then 1 else 0) +
            (∑ T ∈ U, if 1 ≤ T.card ∧ 2 * T.card < n then 2 else 0) := Finset.sum_add_distrib
        _ = 1 + ∑ T ∈ U_lt, 2 := by
            congr 1
            · rw [Finset.sum_ite_eq']
              simp [U]
            · rw [Finset.sum_filter]
    have h2sum : ∑ T ∈ U_lt, 2 = 2 * ∑ T ∈ U_lt, (1 : ℕ) := by
      rw [Finset.mul_sum]; simp
    have hhalf : 2 * ∑ T ∈ U_lt, (1 : ℕ) ≤ 2 ^ n - 2 := sum_twice_choose_lt_half n
    have hS2_eq : S2.card = ∑ T ∈ U, (fiber T).card := hS2_sum
    have hpow2 : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega
  · -- Case c = n: S1 ≤ 1, fiber(∅) = 0, fiber(2k ≥ n) = 0, fiber(1 ≤ k < n/2) ≤ 1
    have hS1_le1 : S1.card ≤ 1 := hS1_bound.2
    let U := (Finset.univ : Finset (Fin n)).powerset
    let U_lt := U.filter (fun T => 1 ≤ T.card ∧ 2 * T.card < n)
    have hsum_le : ∑ T ∈ U, (fiber T).card ≤ ∑ T ∈ U_lt, 1 := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun T _ => ?_
      obtain ⟨R, hRcard, hR⟩ := hfiber_roots T
      rw [← hRcard]
      by_cases hT0 : T = ∅
      · subst hT0
        simp only [Finset.card_empty, Nat.not_le_of_lt zero_lt_one, false_and, ↓reduceIte]
        have h0 := (sumBranch_roots_le_one_of_k0 hn c R hR).1 (by linarith)
        omega
      · have hk1 : 1 ≤ T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT0)
        have hk_le : T.card ≤ n := by
          calc T.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ T
            _ = n := Fintype.card_fin n
        by_cases h2k : 2 * T.card < n
        · simp only [hk1, h2k, and_self, ↓reduceIte]
          exact (sumBranch_roots_lt_half hk1 h2k c R hR).2 (by linarith)
        · simp only [h2k, and_false, ↓reduceIte]
          have h0 := (sumBranch_roots_ge_half hn hk_le (by omega) c R hR).1 (by linarith)
          omega
    have hhalf : 2 * ∑ T ∈ U_lt, (1 : ℕ) ≤ 2 ^ n - 2 := sum_twice_choose_lt_half n
    have hS2_eq : S2.card = ∑ T ∈ U, (fiber T).card := hS2_sum
    have hpow2 : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega
  · -- Case c > n: S1 = 0, fiber(∅) = 0, every nonempty fiber has card ≤ 1 (total ≤ 2^n - 1)
    have hS1_0 : S1.card = 0 := hS1_bound.1 (ne_of_gt hgt)
    let U := (Finset.univ : Finset (Fin n)).powerset
    have hsum_le : ∑ T ∈ U, (fiber T).card ≤ ∑ T ∈ U.erase ∅, 1 := by
      have h0_mem : (∅ : Finset (Fin n)) ∈ U := Finset.mem_powerset.mpr (Finset.empty_subset _)
      rw [← Finset.add_sum_erase U (fun T => (fiber T).card) h0_mem]
      have hfib0 : (fiber ∅).card = 0 := by
        obtain ⟨R, hRcard, hR⟩ := hfiber_roots ∅
        rw [← hRcard]
        exact (sumBranch_roots_le_one_of_k0 hn c R hR).1 hgt.le
      rw [hfib0, zero_add]
      refine Finset.sum_le_sum fun T hT => ?_
      have hT_ne : T ≠ ∅ := (Finset.mem_erase.mp hT).1
      have hk1 : 1 ≤ T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT_ne)
      have hk_le : T.card ≤ n := by
        calc T.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ T
          _ = n := Fintype.card_fin n
      obtain ⟨R, hRcard, hR⟩ := hfiber_roots T
      rw [← hRcard]
      by_cases h2k : 2 * T.card < n
      · exact (sumBranch_roots_lt_half hk1 h2k c R hR).2 hgt.le
      · exact (sumBranch_roots_ge_half hn hk_le (by omega) c R hR).2
    have h0_mem : (∅ : Finset (Fin n)) ∈ U := Finset.mem_powerset.mpr (Finset.empty_subset _)
    have herase_card : (U.erase ∅).card = 2 ^ n - 1 := by
      rw [Finset.card_erase_of_mem h0_mem, hpow_card]
    simp only [Finset.sum_const, smul_eq_mul, mul_one, herase_card] at hsum_le
    have hS2_eq : S2.card = ∑ T ∈ U, (fiber T).card := hS2_sum
    omega

/-- Exact sharp `3 × 3` corollary: `A = B = d • I_3` (`d ≥ 0, lam ≥ 0`) has at most `7` QREs. -/
theorem pos_diag_3x3_le_7 (d lam : ℝ) (hd : 0 ≤ d) (hlam : 0 ≤ lam)
    (S : Finset ((Fin 3 → ℝ) × (Fin 3 → ℝ)))
    (hS : ∀ pq ∈ S, IsLogitQRE (posDiagMat 3 d) (posDiagMat 3 d) lam pq.1 pq.2) :
    S.card ≤ 7 :=
  pos_diag_qre_le_2pow_n_minus_1 (by norm_num) d lam hd hlam S hS

end LogitQRE2
