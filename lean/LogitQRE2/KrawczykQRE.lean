import LogitQRE2.IntervalExp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# General-Dimension Pure-Kernel Krawczyk–Banach Certifier (Normalized & Unnormalized)

Author: Ivan Bešević (Independent Researcher, ORCID: 0009-0004-4124-1465)

Provides:
1. General `d`-dimensional `ℓ_∞` Krawczyk–Banach existence and nonsingularity theorem
   (`krawczyk_exists_regular_zero`) on `closedBox u0 δ ⊆ (Fin d → ℝ)`.
2. Exact partial derivatives of `softmax`, `bimatrixF`, and `unnormF`.
3. Bridge theorem `bimatrix_zero_to_regular_qre` and `bimatrixP_injective`.
4. Pure-kernel `Vec`-memoized box-list certifiers for BOTH:
   - Normalized bimatrix Logit QRE (`checkBimatrixList`, `certify_bimatrix_witness`)
   - Unnormalized exponential fixed points (`checkUnnormList`, `certify_unnorm_witness`)
-/

namespace LogitQRE2

open Set Matrix Finset

/-! ### 1. Closed `ℓ_∞` Boxes and Coordinate-by-Coordinate MVT -/

/-- Closed `ℓ_∞` box in `Fin d → ℝ` centered at `u0` of radius `δ`. -/
def closedBox {d : ℕ} (u0 : Fin d → ℝ) (δ : ℝ) : Set (Fin d → ℝ) :=
  {u | ∀ r : Fin d, |u r - u0 r| ≤ δ}

lemma closedBox_isClosed {d : ℕ} (u0 : Fin d → ℝ) (δ : ℝ) :
    IsClosed (closedBox u0 δ) := by
  have heq : closedBox u0 δ = ⋂ r : Fin d, {u : Fin d → ℝ | |u r - u0 r| ≤ δ} := by
    ext u; simp [closedBox]
  rw [heq]
  exact isClosed_iInter (fun r =>
    isClosed_le ((continuous_apply r).sub continuous_const).abs continuous_const)

lemma mem_closedBox_center {d : ℕ} (u0 : Fin d → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    u0 ∈ closedBox u0 δ := by
  intro r; simp [hδ]

lemma dist_le_of_coord {d : ℕ} (u v : Fin d → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ r : Fin d, |u r - v r| ≤ M) :
    dist u v ≤ M := by
  rw [dist_pi_le_iff hM]
  intro r
  simpa [Real.dist_eq] using h r

lemma coord_abs_le_dist {d : ℕ} (u v : Fin d → ℝ) (r : Fin d) :
    |u r - v r| ≤ dist u v := by
  simpa [Real.dist_eq] using dist_le_pi_dist u v r

/-- 1D MVT along a single coordinate inside `[c0 - δ, c0 + δ]`. -/
lemma mvt_1d_box {g g' : ℝ → ℝ} {a b c0 δ M : ℝ}
    (ha : |a - c0| ≤ δ) (hb : |b - c0| ≤ δ)
    (hderiv : ∀ t, |t - c0| ≤ δ → HasDerivAt g (g' t) t)
    (hbound : ∀ t, |t - c0| ≤ δ → |g' t| ≤ M) :
    |g b - g a| ≤ M * |b - a| := by
  have hconv : Convex ℝ {t : ℝ | |t - c0| ≤ δ} := by
    have heq : {t : ℝ | |t - c0| ≤ δ} = Set.Icc (c0 - δ) (c0 + δ) := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
      constructor <;> intro h <;> constructor <;> linarith
    rw [heq]
    exact convex_Icc _ _
  have hsub : ∀ t ∈ {t : ℝ | |t - c0| ≤ δ},
      HasDerivWithinAt g (g' t) {t : ℝ | |t - c0| ≤ δ} t :=
    fun t ht => (hderiv t ht).hasDerivWithinAt
  have hnorm : ∀ t ∈ {t : ℝ | |t - c0| ≤ δ}, ‖g' t‖ ≤ M := fun t ht => by
    simpa [Real.norm_eq_abs] using hbound t ht
  have h := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hsub hnorm ha hb
  simpa [Real.norm_eq_abs] using h

/-- Coordinate-by-coordinate MVT on `closedBox u0 δ`. -/
lemma lipschitz_on_box {d : ℕ} {u0 : Fin d → ℝ} {δ : ℝ}
    (g : (Fin d → ℝ) → ℝ) {dg : Fin d → (Fin d → ℝ) → ℝ} {M : Fin d → ℝ}
    (hderiv : ∀ w ∈ closedBox u0 δ, ∀ r : Fin d,
      HasDerivAt (fun t => g (Function.update w r t)) (dg r w) (w r))
    (hbound : ∀ w ∈ closedBox u0 δ, ∀ r : Fin d, |dg r w| ≤ M r)
    {u v : Fin d → ℝ} (hu : u ∈ closedBox u0 δ) (hv : v ∈ closedBox u0 δ) :
    |g v - g u| ≤ (∑ r : Fin d, M r) * dist v u := by
  let w : ℕ → (Fin d → ℝ) := fun j r => if r.val < j then v r else u r
  have hw_mem : ∀ j, w j ∈ closedBox u0 δ := by
    intro j r
    dsimp only [w]
    split_ifs
    · exact hv r
    · exact hu r
  have hw_step : ∀ j (hj : j < d),
      |g (w (j + 1)) - g (w j)| ≤ M ⟨j, hj⟩ * dist v u := by
    intro j hj
    let r : Fin d := ⟨j, hj⟩
    have hupd : w (j + 1) = Function.update (w j) r (v r) := by
      ext s
      dsimp only [w, r]
      by_cases hsr : s = ⟨j, hj⟩
      · subst hsr; simp
      · have hne : s.val ≠ j := fun h => hsr (Fin.ext h)
        rw [Function.update_of_ne hsr]
        by_cases hlt : s.val < j
        · have hlt' : s.val < j + 1 := by omega
          simp [hlt, hlt']
        · have hlt' : ¬ s.val < j + 1 := by omega
          simp [hlt, hlt']
    have hwjr : w j r = u r := by simp [w, r]
    have h1d : ∀ t, |t - u0 r| ≤ δ →
        HasDerivAt (fun s => g (Function.update (w j) r s))
          (dg r (Function.update (w j) r t)) t := by
      intro t ht
      have hw'_mem : Function.update (w j) r t ∈ closedBox u0 δ := by
        intro s
        by_cases hsr : s = r
        · subst hsr; simpa [Function.update_self] using ht
        · rw [Function.update_of_ne hsr]; exact hw_mem j s
      have hd := hderiv (Function.update (w j) r t) hw'_mem r
      simpa [Function.update_idem, Function.update_self] using hd
    have h1d_b : ∀ t, |t - u0 r| ≤ δ → |dg r (Function.update (w j) r t)| ≤ M r := by
      intro t ht
      have hw'_mem : Function.update (w j) r t ∈ closedBox u0 δ := by
        intro s
        by_cases hsr : s = r
        · subst hsr; simpa [Function.update_self] using ht
        · rw [Function.update_of_ne hsr]; exact hw_mem j s
      exact hbound _ hw'_mem r
    have hmvt := mvt_1d_box (hu r) (hv r) h1d h1d_b
    have hupd_u : Function.update (w j) r (u r) = w j := by
      rw [← hwjr]; exact Function.update_eq_self r (w j)
    have hstep_eq : g (w (j + 1)) - g (w j) =
        g (Function.update (w j) r (v r)) - g (Function.update (w j) r (u r)) := by
      rw [hupd, hupd_u]
    rw [hstep_eq]
    have hMr_nn : 0 ≤ M r := le_trans (abs_nonneg _) (h1d_b (u r) (hu r))
    calc |g (Function.update (w j) r (v r)) - g (Function.update (w j) r (u r))|
        ≤ M r * |v r - u r| := hmvt
      _ ≤ M r * dist v u := mul_le_mul_of_nonneg_left (coord_abs_le_dist v u r) hMr_nn
  have htel : ∀ n (hn : n ≤ d),
      |g (w n) - g (w 0)| ≤
        (∑ r ∈ Finset.univ.filter (fun r : Fin d => r.val < n), M r) * dist v u := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have hlt : n < d := by omega
      have htri : |g (w (n + 1)) - g (w 0)| ≤
          |g (w (n + 1)) - g (w n)| + |g (w n) - g (w 0)| := by
        have : g (w (n + 1)) - g (w 0) =
            (g (w (n + 1)) - g (w n)) + (g (w n) - g (w 0)) := by ring
        rw [this]; exact abs_add_le _ _
      have hset : Finset.univ.filter (fun r : Fin d => r.val < n + 1) =
          insert ⟨n, hlt⟩ (Finset.univ.filter (fun r : Fin d => r.val < n)) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]
        omega
      have hnotmem : (⟨n, hlt⟩ : Fin d) ∉ Finset.univ.filter (fun r : Fin d => r.val < n) := by
        simp
      rw [hset, Finset.sum_insert hnotmem, add_mul]
      exact le_trans htri (add_le_add (hw_step n hlt) (ih (by omega)))
  have hwk : w d = v := by ext r; simp [w, r.isLt]
  have hw0 : w 0 = u := by ext r; simp [w]
  have hfilt : Finset.univ.filter (fun r : Fin d => r.val < d) = Finset.univ := by ext r; simp
  have hres := htel d (le_refl d)
  rw [hwk, hw0, hfilt] at hres
  exact hres

/-! ### 2. Nonsingularity and `d`-Dimensional Krawczyk–Banach Theorem -/

lemma det_ne_zero_of_infNorm_sub_le_half {d : ℕ} (R J : Matrix (Fin d) (Fin d) ℝ)
    (hdom : ∀ p : Fin d, ∑ q : Fin d, |(1 - R * J) p q| ≤ (1 : ℝ) / 2) :
    Matrix.det R ≠ 0 ∧ Matrix.det J ≠ 0 := by
  have hRJ_det : Matrix.det (R * J) ≠ 0 := by
    apply det_ne_zero_of_mulVec_injective (R * J)
    intro v hv
    by_contra hne
    have hpos : 0 < dist v 0 := dist_pos.mpr hne
    have hcoord : ∀ p : Fin d, |v p| ≤ ((1 : ℝ) / 2) * dist v 0 := by
      intro p
      have heq : v p = ((1 - R * J).mulVec v) p := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, hv, sub_zero]
      rw [heq]
      dsimp only [Matrix.mulVec, dotProduct]
      calc |∑ q : Fin d, (1 - R * J) p q * v q|
          ≤ ∑ q : Fin d, |(1 - R * J) p q * v q| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ q : Fin d, |(1 - R * J) p q| * dist v 0 := by
            apply Finset.sum_le_sum
            intro q _
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left
              (by simpa [Real.dist_eq] using coord_abs_le_dist v 0 q) (abs_nonneg _)
        _ = (∑ q : Fin d, |(1 - R * J) p q|) * dist v 0 := (Finset.sum_mul ..).symm
        _ ≤ ((1 : ℝ) / 2) * dist v 0 :=
            mul_le_mul_of_nonneg_right (hdom p) (le_of_lt hpos)
    have hdist : dist v 0 ≤ ((1 : ℝ) / 2) * dist v 0 := by
      apply dist_le_of_coord v 0 (by positivity)
      intro p; simpa using hcoord p
    linarith
  rw [Matrix.det_mul] at hRJ_det
  exact mul_ne_zero_iff.mp hRJ_det

lemma eq_zero_of_mulVec_eq_zero {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (hR : Matrix.det R ≠ 0) {v : Fin d → ℝ} (hv : R.mulVec v = 0) : v = 0 := by
  have hinv : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R (isUnit_iff_ne_zero.mpr hR)
  calc v = (1 : Matrix (Fin d) (Fin d) ℝ).mulVec v := (Matrix.one_mulVec v).symm
    _ = (R⁻¹ * R).mulVec v := by rw [hinv]
    _ = R⁻¹.mulVec (R.mulVec v) := (Matrix.mulVec_mulVec v R⁻¹ R).symm
    _ = 0 := by rw [hv, Matrix.mulVec_zero]

/-- **General `d`-Dimensional Krawczyk–Banach Theorem.** -/
theorem krawczyk_exists_regular_zero {d : ℕ}
    (F : (Fin d → ℝ) → (Fin d → ℝ))
    (DF : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (u0 : Fin d → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (R : Matrix (Fin d) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ)
    (hderiv : ∀ w ∈ closedBox u0 δ, ∀ i j : Fin d,
      HasDerivAt (fun t => F (Function.update w j t) i) (DF w i j) (w j))
    (hself : ∀ i : Fin d, |(R.mulVec (F u0)) i| ≤ δ / 2)
    (hM : ∀ w ∈ closedBox u0 δ, ∀ i j : Fin d, |(1 - R * DF w) i j| ≤ M i j)
    (hrow : ∀ i : Fin d, ∑ j : Fin d, M i j ≤ (1 : ℝ) / 2) :
    ∃ u ∈ closedBox u0 δ, F u = 0 ∧ (DF u).det ≠ 0 := by
  let K : (Fin d → ℝ) → (Fin d → ℝ) := fun u i => u i - (R.mulVec (F u)) i
  have hK_deriv : ∀ w ∈ closedBox u0 δ, ∀ i j : Fin d,
      HasDerivAt (fun t => K (Function.update w j t) i) ((1 - R * DF w) i j) (w j) := by
    intro w hw i j
    have hd_coord : HasDerivAt (fun t => Function.update w j t i)
        (if i = j then (1 : ℝ) else 0) (w j) := by
      by_cases hij : i = j
      · subst hij; simpa [Function.update_self] using hasDerivAt_id' (w i)
      · simpa [hij, Function.update_of_ne hij] using hasDerivAt_const (w j) (w i)
    have hd_sum : HasDerivAt
        (fun t => ∑ s : Fin d, R i s * F (Function.update w j t) s)
        (∑ s : Fin d, R i s * DF w s j) (w j) := by
      apply HasDerivAt.fun_sum
      intro s _
      exact (hderiv w hw s j).const_mul (R i s)
    have hsub := hd_coord.fun_sub hd_sum
    change HasDerivAt (fun t => Function.update w j t i -
        ∑ s : Fin d, R i s * F (Function.update w j t) s) _ (w j)
    convert hsub using 1
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply]
  have hK_lip : ∀ u ∈ closedBox u0 δ, ∀ v ∈ closedBox u0 δ,
      dist (K v) (K u) ≤ ((1 : ℝ) / 2) * dist v u := by
    intro u hu v hv
    apply dist_le_of_coord (K v) (K u) (by positivity)
    intro i
    have hlip_i := lipschitz_on_box (fun z => K z i)
      (fun w hw j => hK_deriv w hw i j) (fun w hw j => hM w hw i j) hu hv
    exact le_trans hlip_i (mul_le_mul_of_nonneg_right (hrow i) dist_nonneg)
  have hK_maps : ∀ u ∈ closedBox u0 δ, K u ∈ closedBox u0 δ := by
    intro u hu i
    have hstep1 : |K u i - K u0 i| ≤ ((1 : ℝ) / 2) * δ := by
      have h1 := coord_abs_le_dist (K u) (K u0) i
      have h2 := hK_lip u0 (mem_closedBox_center u0 (le_of_lt hδ)) u hu
      have h3 : dist u u0 ≤ δ := dist_le_of_coord u u0 (le_of_lt hδ) hu
      linarith
    have hstep2 : |K u0 i - u0 i| ≤ δ / 2 := by
      have : K u0 i - u0 i = -(R.mulVec (F u0) i) := by dsimp only [K]; ring
      rw [this, abs_neg]
      exact hself i
    have htri : |K u i - u0 i| ≤ |K u i - K u0 i| + |K u0 i - u0 i| := by
      have : K u i - u0 i = (K u i - K u0 i) + (K u0 i - u0 i) := by ring
      rw [this]; exact abs_add_le _ _
    linarith
  have : CompleteSpace (closedBox u0 δ) := (closedBox_isClosed u0 δ).completeSpace_coe
  let Ksub : closedBox u0 δ → closedBox u0 δ := fun u => ⟨K u.1, hK_maps u.1 u.2⟩
  let qK : NNReal := ⟨(1 : ℝ) / 2, by norm_num⟩
  have hqK : qK < 1 := by change ((1 : ℝ) / 2) < 1; norm_num
  have hK_contr : ContractingWith qK Ksub := by
    refine ⟨hqK, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro v u
    exact hK_lip u.1 u.2 v.1 v.2
  let u0sub : closedBox u0 δ := ⟨u0, mem_closedBox_center u0 (le_of_lt hδ)⟩
  obtain ⟨uStar, hfixed, _, _⟩ := hK_contr.exists_fixedPoint u0sub (by simp)
  have hdomStar : ∀ i : Fin d, ∑ j : Fin d, |(1 - R * DF uStar.1) i j| ≤ (1 : ℝ) / 2 := by
    intro i
    exact le_trans (Finset.sum_le_sum fun j _ => hM uStar.1 uStar.2 i j) (hrow i)
  have hdet := det_ne_zero_of_infNorm_sub_le_half R (DF uStar.1) hdomStar
  have hF0 : F uStar.1 = 0 := by
    apply eq_zero_of_mulVec_eq_zero R hdet.1
    ext i
    have hi : uStar.1 i - R.mulVec (F uStar.1) i = uStar.1 i :=
      congrFun (congrArg Subtype.val hfixed) i
    rw [Pi.zero_apply]
    linarith
  exact ⟨uStar.1, uStar.2, hF0, hdet.2⟩

/-! ### 3. Exact Derivatives of `softmax`, `bimatrixF`, and `unnormF` -/

lemma hasDerivAt_softmax {n : ℕ} [Nonempty (Fin n)] {f : ℝ → Fin n → ℝ}
    {v v' : Fin n → ℝ} {t : ℝ}
    (hf : ∀ k : Fin n, HasDerivAt (fun s => f s k) (v' k) t)
    (hf0 : ∀ k : Fin n, f t k = v k) (i : Fin n) :
    HasDerivAt (fun s => softmax (f s) i) ((softmaxJac (softmax v)).mulVec v' i) t := by
  have hnum : HasDerivAt (fun s => Real.exp (f s i)) (Real.exp (v i) * v' i) t := by
    have h := (hf i).exp
    rwa [hf0 i] at h
  have hden : HasDerivAt (fun s => ∑ k : Fin n, Real.exp (f s k))
      (∑ k : Fin n, Real.exp (v k) * v' k) t := by
    have h : HasDerivAt (fun s => ∑ k : Fin n, Real.exp (f s k))
        (∑ k : Fin n, Real.exp (f t k) * v' k) t :=
      HasDerivAt.fun_sum fun k _ => (hf k).exp
    convert h using 1
    exact Finset.sum_congr rfl fun k _ => by rw [hf0 k]
  have hZ_eq : (∑ k : Fin n, Real.exp (f t k)) = ∑ k : Fin n, Real.exp (v k) :=
    Finset.sum_congr rfl fun k _ => by rw [hf0 k]
  have hZ_ne : (∑ k : Fin n, Real.exp (f t k)) ≠ 0 := by
    rw [hZ_eq]; exact ne_of_gt (sum_exp_pos v)
  have hdiv := hnum.fun_div hden hZ_ne
  change HasDerivAt (fun s => Real.exp (f s i) / ∑ k : Fin n, Real.exp (f s k)) _ t
  convert hdiv using 1
  rw [softmaxJac_mulVec, hZ_eq, hf0 i]
  unfold softmax
  set Z : ℝ := ∑ k : Fin n, Real.exp (v k)
  have hZ : Z ≠ 0 := ne_of_gt (sum_exp_pos v)
  have hsum_div : (∑ k : Fin n, Real.exp (v k) / Z * v' k) =
      (∑ k : Fin n, Real.exp (v k) * v' k) / Z := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hsum_div]
  field_simp [hZ]

/-- Lift `u : Fin d → ℝ` to `Fin (d + 1) → ℝ` by appending `0` at `Fin.last d`. -/
def liftLogit {d : ℕ} (u : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  Fin.snoc u 0

lemma liftLogit_castSucc {d : ℕ} (u : Fin d → ℝ) (r : Fin d) :
    liftLogit u r.castSucc = u r := by
  simp [liftLogit, Fin.snoc_castSucc]

lemma liftLogit_last {d : ℕ} (u : Fin d → ℝ) :
    liftLogit u (Fin.last d) = 0 := by
  simp [liftLogit, Fin.snoc_last]

noncomputable def bimatrixP {d : ℕ} (u : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  softmax (liftLogit u)

noncomputable def bimatrixQ {d n : ℕ} (B : Matrix (Fin (d + 1)) (Fin n) ℝ)
    (lam : ℝ) (u : Fin d → ℝ) : Fin n → ℝ :=
  softmax (lam • Bᵀ.mulVec (bimatrixP u))

noncomputable def bimatrixF {d n : ℕ} (A B : Matrix (Fin (d + 1)) (Fin n) ℝ)
    (lam : ℝ) (u : Fin d → ℝ) : Fin d → ℝ :=
  fun r =>
    let q := bimatrixQ B lam u
    u r - lam * (A.mulVec q r.castSucc - A.mulVec q (Fin.last d))

noncomputable def bimatrixDF {d n : ℕ} (A B : Matrix (Fin (d + 1)) (Fin n) ℝ)
    (lam : ℝ) (u : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun r s =>
    let p := bimatrixP u
    let q := bimatrixQ B lam u
    let dp : Fin (d + 1) → ℝ := fun i => p i * ((if i = s.castSucc then 1 else 0) - p s.castSucc)
    let dq : Fin n → ℝ := (softmaxJac q).mulVec (lam • Bᵀ.mulVec dp)
    let dv : Fin (d + 1) → ℝ := lam • A.mulVec dq
    (if r = s then 1 else 0) - (dv r.castSucc - dv (Fin.last d))

lemma bimatrixP_injective {d : ℕ} : Function.Injective (bimatrixP (d := d)) := by
  intro u1 u2 h
  ext r
  have hr : bimatrixP u1 r.castSucc / bimatrixP u1 (Fin.last d) =
      bimatrixP u2 r.castSucc / bimatrixP u2 (Fin.last d) := by
    rw [h]
  unfold bimatrixP at hr
  rw [softmax_ratio, softmax_ratio, liftLogit_castSucc, liftLogit_last,
      liftLogit_castSucc, liftLogit_last, sub_zero, sub_zero] at hr
  exact Real.exp_injective hr

lemma hasDerivAt_bimatrixF {d n : ℕ} [Nonempty (Fin n)]
    (A B : Matrix (Fin (d + 1)) (Fin n) ℝ) (lam : ℝ)
    (u : Fin d → ℝ) (r s : Fin d) :
    HasDerivAt (fun t => bimatrixF A B lam (Function.update u s t) r)
      (bimatrixDF A B lam u r s) (u s) := by
  have hlift : ∀ i : Fin (d + 1),
      HasDerivAt (fun t => liftLogit (Function.update u s t) i)
        (if i = s.castSucc then 1 else 0) (u s) := by
    intro i
    refine Fin.lastCases ?_ ?_ i
    · have hne : (Fin.last d : Fin (d + 1)) ≠ s.castSucc := (Fin.castSucc_ne_last s).symm
      simp only [liftLogit_last, hne, ↓reduceIte]
      exact hasDerivAt_const (u s) 0
    · intro k
      simp only [liftLogit_castSucc]
      by_cases hks : k = s
      · subst hks
        simp only [Function.update_self, ↓reduceIte]
        exact hasDerivAt_id' (u k)
      · have hne : k.castSucc ≠ s.castSucc := fun h => hks (Fin.castSucc_injective d h)
        simp only [Function.update_of_ne hks, hne, ↓reduceIte]
        exact hasDerivAt_const (u s) (u k)
  have hlift0 : ∀ i : Fin (d + 1), liftLogit (Function.update u s (u s)) i = liftLogit u i := by
    intro i; simp [Function.update_eq_self]
  let p := bimatrixP u
  let dp : Fin (d + 1) → ℝ := fun i => p i * ((if i = s.castSucc then 1 else 0) - p s.castSucc)
  have hdp_eq : ∀ i : Fin (d + 1),
      (softmaxJac p).mulVec (fun k => if k = s.castSucc then (1 : ℝ) else 0) i = dp i := by
    intro i
    rw [softmaxJac_mulVec]
    dsimp only [dp]
    congr 1
    simp
  have hp_deriv : ∀ i : Fin (d + 1),
      HasDerivAt (fun t => bimatrixP (Function.update u s t) i) (dp i) (u s) := by
    intro i
    rw [← hdp_eq i]
    exact hasDerivAt_softmax hlift hlift0 i
  let wq : Fin n → ℝ := lam • Bᵀ.mulVec dp
  have hwq_deriv : ∀ j : Fin n,
      HasDerivAt (fun t => (lam • Bᵀ.mulVec (bimatrixP (Function.update u s t))) j)
        (wq j) (u s) := by
    intro j
    have hsum : HasDerivAt
        (fun t => ∑ i : Fin (d + 1), B i j * bimatrixP (Function.update u s t) i)
        (∑ i : Fin (d + 1), B i j * dp i) (u s) :=
      HasDerivAt.fun_sum fun i _ => (hp_deriv i).const_mul (B i j)
    simpa [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, wq] using
      hsum.const_mul lam
  have hwq0 : ∀ j : Fin n,
      (lam • Bᵀ.mulVec (bimatrixP (Function.update u s (u s)))) j =
        (lam • Bᵀ.mulVec p) j := by
    intro j; simp [Function.update_eq_self, p]
  let q := bimatrixQ B lam u
  let dq : Fin n → ℝ := (softmaxJac q).mulVec wq
  have hq_deriv : ∀ j : Fin n,
      HasDerivAt (fun t => bimatrixQ B lam (Function.update u s t) j) (dq j) (u s) :=
    fun j => hasDerivAt_softmax hwq_deriv hwq0 j
  let dv : Fin (d + 1) → ℝ := lam • A.mulVec dq
  have hdv_deriv : ∀ i : Fin (d + 1),
      HasDerivAt (fun t => lam * A.mulVec (bimatrixQ B lam (Function.update u s t)) i)
        (dv i) (u s) := by
    intro i
    have hsum : HasDerivAt
        (fun t => ∑ j : Fin n, A i j * bimatrixQ B lam (Function.update u s t) j)
        (∑ j : Fin n, A i j * dq j) (u s) :=
      HasDerivAt.fun_sum fun j _ => (hq_deriv j).const_mul (A i j)
    simpa [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, dv] using hsum.const_mul lam
  have hu_deriv : HasDerivAt (fun t => Function.update u s t r)
      (if r = s then (1 : ℝ) else 0) (u s) := by
    by_cases hrs : r = s
    · subst hrs; simpa [Function.update_self] using hasDerivAt_id' (u r)
    · simpa [hrs, Function.update_of_ne hrs] using hasDerivAt_const (u s) (u r)
  have hdiff : HasDerivAt
      (fun t => lam * A.mulVec (bimatrixQ B lam (Function.update u s t)) r.castSucc -
                lam * A.mulVec (bimatrixQ B lam (Function.update u s t)) (Fin.last d))
      (dv r.castSucc - dv (Fin.last d)) (u s) :=
    (hdv_deriv r.castSucc).fun_sub (hdv_deriv (Fin.last d))
  have hfinal := hu_deriv.fun_sub hdiff
  have hfn : (fun t => bimatrixF A B lam (Function.update u s t) r) =
      (fun t => Function.update u s t r -
        (lam * A.mulVec (bimatrixQ B lam (Function.update u s t)) r.castSucc -
         lam * A.mulVec (bimatrixQ B lam (Function.update u s t)) (Fin.last d))) := by
    ext t; unfold bimatrixF; ring
  rw [hfn]
  exact hfinal

theorem bimatrix_zero_to_regular_qre {d n : ℕ} [Nonempty (Fin n)]
    (A B : Matrix (Fin (d + 1)) (Fin n) ℝ) (lam : ℝ) (u : Fin d → ℝ)
    (hF : bimatrixF A B lam u = 0)
    (hDF : (bimatrixDF A B lam u).det ≠ 0) :
    IsRegularLogitQRE A B lam (bimatrixP u) (bimatrixQ B lam u) := by
  let p := bimatrixP u
  let q := bimatrixQ B lam u
  constructor
  · refine ⟨?_, rfl⟩
    have hshift_eq : liftLogit u =
        fun i => (lam • A.mulVec q) i + (-(lam * A.mulVec q (Fin.last d))) := by
      ext i
      refine Fin.lastCases ?_ ?_ i
      · simp [liftLogit_last, Pi.smul_apply, smul_eq_mul]
      · intro r
        have hr := congrFun hF r
        simp only [bimatrixF, Pi.zero_apply] at hr
        simp only [liftLogit_castSucc, Pi.smul_apply, smul_eq_mul]
        linarith
    change softmax (liftLogit u) = softmax (lam • A.mulVec q)
    rw [hshift_eq, softmax_shift_invariant]
  · apply det_ne_zero_of_mulVec_injective
    intro z hz
    let dzp : Fin (d + 1) → ℝ := fun i => z (Sum.inl i)
    let dzq : Fin n → ℝ := fun j => z (Sum.inr j)
    have hzp : dzp = lam • (softmaxJac p * A).mulVec dzq := by
      ext i
      have hi := congrFun hz (Sum.inl i)
      simp only [qreJacobian, Matrix.fromBlocks_mulVec, Sum.elim_inl, Pi.zero_apply,
        Matrix.one_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.neg_apply,
        Pi.smul_apply, smul_eq_mul] at hi
      change dzp i + -(lam * (softmaxJac p * A).mulVec dzq i) = 0 at hi
      change dzp i = lam * (softmaxJac p * A).mulVec dzq i
      linarith
    have hzq : dzq = lam • (softmaxJac q * Bᵀ).mulVec dzp := by
      ext j
      have hj := congrFun hz (Sum.inr j)
      simp only [qreJacobian, Matrix.fromBlocks_mulVec, Sum.elim_inr, Pi.zero_apply,
        Matrix.one_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.neg_apply,
        Pi.smul_apply, smul_eq_mul] at hj
      change -(lam * (softmaxJac q * Bᵀ).mulVec dzp j) + dzq j = 0 at hj
      change dzq j = lam * (softmaxJac q * Bᵀ).mulVec dzp j
      linarith
    let w : Fin (d + 1) → ℝ := lam • A.mulVec dzq
    let du : Fin d → ℝ := fun r => w r.castSucc - w (Fin.last d)
    have hpsum : ∑ k : Fin (d + 1), p k = 1 := softmax_sum_one _
    have hdzp_eq : dzp = (softmaxJac p).mulVec (liftLogit du) := by
      ext i
      rw [hzp]
      have h1 : (lam • (softmaxJac p * A).mulVec dzq) i = (softmaxJac p).mulVec w i := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
      rw [h1, softmaxJac_mulVec, softmaxJac_mulVec]
      have hlift_du : ∀ k : Fin (d + 1), liftLogit du k = w k - w (Fin.last d) := by
        intro k
        refine Fin.lastCases ?_ ?_ k
        · simp [liftLogit_last]
        · intro r; simp [liftLogit_castSucc, du]
      rw [hlift_du i]
      have hsum_shift : ∑ k : Fin (d + 1), p k * liftLogit du k =
          (∑ k : Fin (d + 1), p k * w k) - w (Fin.last d) := by
        calc ∑ k : Fin (d + 1), p k * liftLogit du k
            = ∑ k : Fin (d + 1), (p k * w k - p k * w (Fin.last d)) :=
              Finset.sum_congr rfl fun k _ => by rw [hlift_du k]; ring
          _ = (∑ k : Fin (d + 1), p k * w k) - (∑ k : Fin (d + 1), p k) * w (Fin.last d) := by
              rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
          _ = (∑ k : Fin (d + 1), p k * w k) - w (Fin.last d) := by rw [hpsum, one_mul]
      rw [hsum_shift]
      ring
    let dp_col : Fin d → Fin (d + 1) → ℝ := fun s i =>
      p i * ((if i = s.castSucc then 1 else 0) - p s.castSucc)
    have hdzp_lin : ∀ i : Fin (d + 1), dzp i = ∑ s : Fin d, du s * dp_col s i := by
      intro i
      rw [hdzp_eq, softmaxJac_mulVec]
      have hlift_sum : ∀ k : Fin (d + 1),
          liftLogit du k = ∑ s : Fin d, du s * (if k = s.castSucc then (1 : ℝ) else 0) := by
        intro k
        refine Fin.lastCases ?_ ?_ k
        · rw [liftLogit_last]
          symm
          exact Finset.sum_eq_zero fun s _ => by simp [(Fin.castSucc_ne_last s).symm]
        · intro r
          rw [liftLogit_castSucc, Finset.sum_eq_single r]
          · simp
          · intro s _ hne
            have : r.castSucc ≠ s.castSucc := fun h => hne (Fin.castSucc_injective d h).symm
            simp [this]
          · intro h; exact absurd (Finset.mem_univ r) h
      have hterm2 : ∑ k : Fin (d + 1), p k * liftLogit du k =
          ∑ s : Fin d, du s * p s.castSucc := by
        rw [Fin.sum_univ_castSucc, liftLogit_last, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [liftLogit_castSucc]; ring
      rw [hlift_sum i, hterm2, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      dsimp only [dp_col]; ring
    let dq_col : Fin d → Fin n → ℝ := fun s => (softmaxJac q).mulVec (lam • Bᵀ.mulVec (dp_col s))
    have hdzq_lin : ∀ j : Fin n, dzq j = ∑ s : Fin d, du s * dq_col s j := by
      intro j
      rw [hzq]
      have h1 : (lam • (softmaxJac q * Bᵀ).mulVec dzp) j =
          (softmaxJac q).mulVec (lam • Bᵀ.mulVec dzp) j := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
      rw [h1]
      have hBT : ∀ k : Fin n, (lam • Bᵀ.mulVec dzp) k =
          ∑ s : Fin d, du s * (lam • Bᵀ.mulVec (dp_col s)) k := by
        intro k
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        simp_rw [hdzp_lin, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        refine Finset.sum_congr rfl fun i _ => by ring
      simp only [Matrix.mulVec, dotProduct]
      simp_rw [hBT, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      dsimp only [dq_col, Matrix.mulVec, dotProduct]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    let dv_col : Fin d → Fin (d + 1) → ℝ := fun s => lam • A.mulVec (dq_col s)
    have hw_lin : ∀ i : Fin (d + 1), w i = ∑ s : Fin d, du s * dv_col s i := by
      intro i
      simp only [w, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      simp_rw [hdzq_lin, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      dsimp only [dv_col, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hDF_du : (bimatrixDF A B lam u).mulVec du = 0 := by
      ext r
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, bimatrixDF]
      have hsub : ∑ s : Fin d,
          ((if r = s then (1 : ℝ) else 0) - (dv_col s r.castSucc - dv_col s (Fin.last d))) * du s =
          du r - (w r.castSucc - w (Fin.last d)) := by
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        have h1 : (∑ s : Fin d, (if r = s then (1 : ℝ) else 0) * du s) = du r := by simp
        have h2a : (∑ s : Fin d, dv_col s r.castSucc * du s) = w r.castSucc := by
          rw [hw_lin r.castSucc]; exact Finset.sum_congr rfl fun s _ => by ring
        have h2b : (∑ s : Fin d, dv_col s (Fin.last d) * du s) = w (Fin.last d) := by
          rw [hw_lin (Fin.last d)]; exact Finset.sum_congr rfl fun s _ => by ring
        rw [h1, h2a, h2b]
      change ∑ s : Fin d,
          ((if r = s then (1 : ℝ) else 0) - (dv_col s r.castSucc - dv_col s (Fin.last d))) * du s = 0
      rw [hsub]
      dsimp only [du]; ring
    have hdu0 : du = 0 := eq_zero_of_mulVec_eq_zero _ hDF hDF_du
    have hdzp0 : dzp = 0 := by
      ext i; rw [hdzp_lin i, hdu0]; simp
    have hdzq0 : dzq = 0 := by
      rw [hzq, hdzp0, Matrix.mulVec_zero, smul_zero]
    ext x
    cases x with
    | inl i => exact congrFun hdzp0 i
    | inr j => exact congrFun hdzq0 j

/-- Exact partial derivative of `unnormF`. -/
lemma hasDerivAt_unnormF {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin m → ℝ) (i k : Fin m) :
    HasDerivAt (fun t => unnormF A B (Function.update u k t) i)
      (unnormDF A B u i k) (u k) := by
  have hupd_exp : ∀ l : Fin m,
      HasDerivAt (fun t => Real.exp (Function.update u k t l))
        (if l = k then Real.exp (u k) else 0) (u k) := by
    intro l
    by_cases hlk : l = k
    · subst hlk
      simp only [Function.update_self, ↓reduceIte]
      exact Real.hasDerivAt_exp (u l)
    · simp only [Function.update_of_ne hlk, hlk, ↓reduceIte]
      exact hasDerivAt_const (u k) (Real.exp (u l))
  have hy_deriv : ∀ j : Fin n,
      HasDerivAt (fun t => unnormY B (Function.update u k t) j)
        (unnormY B u j * (B k j * Real.exp (u k))) (u k) := by
    intro j
    have hsum : HasDerivAt
        (fun t => ∑ l : Fin m, B l j * Real.exp (Function.update u k t l))
        (∑ l : Fin m, B l j * (if l = k then Real.exp (u k) else 0)) (u k) :=
      HasDerivAt.fun_sum fun l _ => (hupd_exp l).const_mul (B l j)
    have hsum_val : (∑ l : Fin m, B l j * (if l = k then Real.exp (u k) else 0)) =
        B k j * Real.exp (u k) := by
      simp [mul_ite]
    rw [hsum_val] at hsum
    have hexp := hsum.exp
    have hupd_eq : Function.update u k (u k) = u := Function.update_eq_self k u
    change HasDerivAt (fun t => Real.exp (∑ l : Fin m, B l j * Real.exp (Function.update u k t l)))
      _ (u k)
    convert hexp using 1
    simp [unnormY, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  have hAy : HasDerivAt
      (fun t => ∑ j : Fin n, A i j * unnormY B (Function.update u k t) j)
      ((∑ j : Fin n, A i j * unnormY B u j * B k j) * Real.exp (u k)) (u k) := by
    have h : HasDerivAt
        (fun t => ∑ j : Fin n, A i j * unnormY B (Function.update u k t) j)
        (∑ j : Fin n, A i j * (unnormY B u j * (B k j * Real.exp (u k)))) (u k) :=
      HasDerivAt.fun_sum fun j _ => (hy_deriv j).const_mul (A i j)
    convert h using 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hu : HasDerivAt (fun t => Function.update u k t i)
      (if i = k then (1 : ℝ) else 0) (u k) := by
    by_cases hik : i = k
    · subst hik; simpa [Function.update_self] using hasDerivAt_id' (u i)
    · simpa [hik, Function.update_of_ne hik] using hasDerivAt_const (u k) (u i)
  exact hu.fun_sub hAy

/-! ### 4. Fast Length-Indexed Vectors `Vec` and Certified Box Framework -/

inductive Vec (α : Type) : ℕ → Type
  | nil : Vec α 0
  | cons : {n : ℕ} → α → Vec α n → Vec α (n + 1)

def Vec.get {α : Type} : {n : ℕ} → Vec α n → Fin n → α
  | _ + 1, .cons a _, ⟨0, _⟩ => a
  | _ + 1, .cons _ as, ⟨i + 1, h⟩ => Vec.get as ⟨i, Nat.lt_of_succ_lt_succ h⟩

def Vec.ofFn {α : Type} : {n : ℕ} → (Fin n → α) → Vec α n
  | 0, _ => .nil
  | _ + 1, f => .cons (f 0) (Vec.ofFn (fun i => f i.succ))

lemma Vec.get_ofFn {α : Type} : {n : ℕ} → (f : Fin n → α) → (i : Fin n) →
    (Vec.ofFn f).get i = f i
  | _ + 1, _, ⟨0, _⟩ => rfl
  | _ + 1, f, ⟨i + 1, h⟩ => Vec.get_ofFn (fun j => f j.succ) ⟨i, Nat.lt_of_succ_lt_succ h⟩

def Vec.map {α β : Type} (f : α → β) : {n : ℕ} → Vec α n → Vec β n
  | 0, .nil => .nil
  | _ + 1, .cons a as => .cons (f a) (Vec.map f as)

lemma Vec.get_map {α β : Type} (f : α → β) : {n : ℕ} → (v : Vec α n) → (i : Fin n) →
    (v.map f).get i = f (v.get i)
  | _ + 1, .cons _ _, ⟨0, _⟩ => rfl
  | _ + 1, .cons _ as, ⟨i + 1, h⟩ => Vec.get_map f as ⟨i, Nat.lt_of_succ_lt_succ h⟩

def allFin (n : ℕ) (p : Fin n → Bool) : Bool :=
  let rec go : (i : ℕ) → i ≤ n → Bool
    | 0, _ => true
    | i + 1, hi => p ⟨i, hi⟩ && go i (Nat.le_of_succ_le hi)
  go n le_rfl

private lemma allFin_go_eq {n : ℕ} (p : Fin n → Bool) :
    ∀ (i : ℕ) (hi : i ≤ n),
      allFin.go n p i hi = true ↔ ∀ j : Fin n, j.val < i → p j = true
  | 0, _ => by simp [allFin.go]
  | i + 1, hi => by
    unfold allFin.go
    rw [Bool.and_eq_true, allFin_go_eq p i (Nat.le_of_succ_le hi)]
    constructor
    · rintro ⟨h1, h2⟩ j hj
      by_cases hlt : j.val < i
      · exact h2 j hlt
      · have heq : j = ⟨i, hi⟩ := Fin.ext (by dsimp; omega)
        subst heq; exact h1
    · intro h
      exact ⟨h ⟨i, hi⟩ (by dsimp; omega), fun j hj => h j (by omega)⟩

lemma allFin_iff {n : ℕ} (p : Fin n → Bool) :
    allFin n p = true ↔ ∀ i : Fin n, p i = true := by
  unfold allFin
  rw [allFin_go_eq]
  exact ⟨fun h i => h i i.isLt, fun h i _ => h i⟩

def anyFin (n : ℕ) (p : Fin n → Bool) : Bool :=
  let rec go : (i : ℕ) → i ≤ n → Bool
    | 0, _ => false
    | i + 1, hi => p ⟨i, hi⟩ || go i (Nat.le_of_succ_le hi)
  go n le_rfl

private lemma anyFin_go_eq {n : ℕ} (p : Fin n → Bool) :
    ∀ (i : ℕ) (hi : i ≤ n),
      anyFin.go n p i hi = true ↔ ∃ j : Fin n, j.val < i ∧ p j = true
  | 0, _ => by simp [anyFin.go]
  | i + 1, hi => by
    unfold anyFin.go
    rw [Bool.or_eq_true, anyFin_go_eq p i (Nat.le_of_succ_le hi)]
    constructor
    · rintro (h1 | ⟨j, hj, hp⟩)
      · exact ⟨⟨i, hi⟩, by dsimp; omega, h1⟩
      · exact ⟨j, by omega, hp⟩
    · rintro ⟨j, hj, hp⟩
      by_cases hlt : j.val < i
      · exact Or.inr ⟨j, hlt, hp⟩
      · left
        have heq : j = ⟨i, hi⟩ := Fin.ext (by dsimp; omega)
        subst heq; exact hp

lemma anyFin_iff {n : ℕ} (p : Fin n → Bool) :
    anyFin n p = true ↔ ∃ i : Fin n, p i = true := by
  unfold anyFin
  rw [anyFin_go_eq]
  exact ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, i.isLt, h⟩⟩

def softmaxVecWithDen {n : ℕ} [NeZero n] (k : ℕ) (V : Vec QIv n) : Vec QIv n × ℤ :=
  let M := maxFinHi V.get
  let E := Vec.ofFn (fun j => QIv.expNeg k ⟨M - (V.get j).hi, M - (V.get j).lo⟩)
  let Z := sumFinQIv E.get
  (E.map (fun e => QIv.divPosNonneg e Z), Z.lo)

lemma softmaxVecWithDen_eq {n : ℕ} [NeZero n] (k : ℕ) (V : Vec QIv n) :
    (∀ i : Fin n, (softmaxVecWithDen k V).1.get i = softmaxQIv k V.get i) ∧
    (softmaxVecWithDen k V).2 = (softmaxQIvWithDen k V.get).2 := by
  unfold softmaxVecWithDen softmaxQIv softmaxQIvWithDen softmaxExps
  dsimp only
  have hE : (Vec.ofFn (fun j => QIv.expNeg k ⟨maxFinHi V.get - (V.get j).hi,
      maxFinHi V.get - (V.get j).lo⟩)).get =
      fun j => QIv.expNeg k ⟨maxFinHi V.get - (V.get j).hi, maxFinHi V.get - (V.get j).lo⟩ := by
    funext j; exact Vec.get_ofFn _ j
  constructor
  · intro i; rw [Vec.get_map, Vec.get_ofFn, hE]
  · rw [hE]

structure CertBox (d : ℕ) where
  center : Fin d → ℤ
  R : Fin d → Fin d → ℤ

noncomputable def CertBox.centerR {d : ℕ} (box : CertBox d) : Fin d → ℝ :=
  fun r => (box.center r : ℝ) / (qScale : ℝ)

noncomputable def CertBox.matR {d : ℕ} (box : CertBox d) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => (box.R i j : ℝ) / (qScale : ℝ)

def boxPairDisjoint {d : ℕ} (rInt : ℤ) (b1 b2 : CertBox d) : Bool :=
  anyFin d (fun r => decide (2 * rInt < |b1.center r - b2.center r|))

def boxesDisjoint {d : ℕ} (rInt : ℤ) : List (CertBox d) → Bool
  | [] => true
  | b :: bs => bs.all (boxPairDisjoint rInt b) && boxesDisjoint rInt bs

lemma disjoint_of_boxPairDisjoint {d : ℕ} {rInt : ℤ} {b1 b2 : CertBox d}
    (hdisj : boxPairDisjoint rInt b1 b2 = true)
    {u1 u2 : Fin d → ℝ}
    (h1 : u1 ∈ closedBox b1.centerR ((rInt : ℝ) / (qScale : ℝ)))
    (h2 : u2 ∈ closedBox b2.centerR ((rInt : ℝ) / (qScale : ℝ))) :
    u1 ≠ u2 := by
  have hS : (0 : ℝ) < (qScale : ℝ) := qScale_pos_real
  obtain ⟨r, hr⟩ := (anyFin_iff _).mp hdisj
  have hltZ : 2 * rInt < |b1.center r - b2.center r| := of_decide_eq_true hr
  have hltR : 2 * ((rInt : ℝ) / (qScale : ℝ)) < |b1.centerR r - b2.centerR r| := by
    have h1R : ((2 * rInt : ℤ) : ℝ) < ((|b1.center r - b2.center r| : ℤ) : ℝ) := by
      exact_mod_cast hltZ
    push_cast at h1R
    have hdiv : 2 * (rInt : ℝ) / (qScale : ℝ) < |(b1.center r : ℝ) - (b2.center r : ℝ)| / (qScale : ℝ) :=
      div_lt_div_of_pos_right h1R hS
    unfold CertBox.centerR
    rw [← sub_div, abs_div, abs_of_pos hS]
    have hmul : 2 * ((rInt : ℝ) / (qScale : ℝ)) = 2 * (rInt : ℝ) / (qScale : ℝ) := by ring
    linarith
  intro heq
  subst heq
  have htri : |b1.centerR r - b2.centerR r| ≤ |u1 r - b1.centerR r| + |u1 r - b2.centerR r| := by
    have hrew : b1.centerR r - b2.centerR r = -(u1 r - b1.centerR r) + (u1 r - b2.centerR r) := by ring
    rw [hrew]
    calc |-(u1 r - b1.centerR r) + (u1 r - b2.centerR r)|
        ≤ |-(u1 r - b1.centerR r)| + |u1 r - b2.centerR r| := abs_add_le _ _
      _ = |u1 r - b1.centerR r| + |u1 r - b2.centerR r| := by rw [abs_neg]
  linarith [h1 r, h2 r]

theorem finset_of_certified_disjoint_boxes {d : ℕ} {α : Type*} [DecidableEq α]
    (P : α → Prop) (embed : (Fin d → ℝ) → α) (hinj : Function.Injective embed)
    (rInt : ℤ) (boxes : List (CertBox d))
    (hcert : ∀ b ∈ boxes, ∃ u ∈ closedBox b.centerR ((rInt : ℝ) / (qScale : ℝ)), P (embed u))
    (hdisj : boxesDisjoint rInt boxes = true) :
    ∃ S : Finset α, S.card = boxes.length ∧ ∀ x ∈ S, P x := by
  suffices h : ∃ S : Finset α, S.card = boxes.length ∧
      ∀ x ∈ S, P x ∧ ∃ b ∈ boxes, ∃ u ∈ closedBox b.centerR ((rInt : ℝ) / (qScale : ℝ)),
        x = embed u by
    rcases h with ⟨S, hcard, hmem⟩
    exact ⟨S, hcard, fun x hx => (hmem x hx).1⟩
  induction boxes with
  | nil => exact ⟨∅, rfl, by simp⟩
  | cons b bs ih =>
    simp only [boxesDisjoint, Bool.and_eq_true, List.all_eq_true] at hdisj
    rcases hdisj with ⟨hall_disj, hbs_disj⟩
    obtain ⟨u, hu_box, hu_P⟩ := hcert b List.mem_cons_self
    obtain ⟨S', hS'_card, hS'_mem⟩ :=
      ih (fun b' hb' => hcert b' (List.mem_cons_of_mem b hb')) hbs_disj
    have hnotmem : embed u ∉ S' := by
      intro hmem
      obtain ⟨_, b', hb', u', hu'_box, heq⟩ := hS'_mem (embed u) hmem
      have hu_eq : u = u' := hinj heq
      exact disjoint_of_boxPairDisjoint (hall_disj b' hb') hu_box hu'_box hu_eq
    refine ⟨insert (embed u) S', ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hnotmem, hS'_card]; rfl
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact ⟨hu_P, b, List.mem_cons_self, u, hu_box, rfl⟩
      · obtain ⟨hxP, b', hb', u', hu'_box, heq⟩ := hS'_mem x hx'
        exact ⟨hxP, b', List.mem_cons_of_mem b hb', u', hu'_box, heq⟩

def checkKrawczykBounds {d : ℕ} (rInt : ℤ) (R : Fin d → Fin d → ℤ)
    (F0 : Vec QIv d) (DF : Vec (Vec QIv d) d) : Bool :=
  allFin d fun i =>
    let rf := sumFinQIv fun s => QIv.mul (QIv.point (R i s)) (F0.get s)
    let rowQ := sumFinInt fun j =>
      let acc := sumFinQIv fun s => QIv.mul (QIv.point (R i s)) ((DF.get s).get j)
      let entry := QIv.sub (if i = j then QIv.one else QIv.zero) acc
      entry.absMax
    decide (2 * rf.absMax ≤ rInt) && decide (2 * rowQ ≤ qScale)

lemma krawczyk_of_checkKrawczykBounds {d : ℕ}
    (F : (Fin d → ℝ) → (Fin d → ℝ))
    (DF : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (rInt : ℤ) (hr : 0 < rInt) (box : CertBox d)
    (F0v : Vec QIv d) (DFv : Vec (Vec QIv d) d)
    (hderiv : ∀ w ∈ closedBox box.centerR ((rInt : ℝ) / (qScale : ℝ)), ∀ i j : Fin d,
      HasDerivAt (fun t => F (Function.update w j t) i) (DF w i j) (w j))
    (hF0 : ∀ i : Fin d, (F0v.get i).mem (F box.centerR i))
    (hDF : ∀ w ∈ closedBox box.centerR ((rInt : ℝ) / (qScale : ℝ)), ∀ i j : Fin d,
      ((DFv.get i).get j).mem (DF w i j))
    (hchk : checkKrawczykBounds rInt box.R F0v DFv = true) :
    ∃ u ∈ closedBox box.centerR ((rInt : ℝ) / (qScale : ℝ)), F u = 0 ∧ (DF u).det ≠ 0 := by
  have hS : (0 : ℝ) < (qScale : ℝ) := qScale_pos_real
  have hδ : 0 < (rInt : ℝ) / (qScale : ℝ) := div_pos (by exact_mod_cast hr) hS
  let M : Matrix (Fin d) (Fin d) ℝ := fun i j =>
    let acc := sumFinQIv fun s => QIv.mul (QIv.point (box.R i s)) ((DFv.get s).get j)
    let entry := QIv.sub (if i = j then QIv.one else QIv.zero) acc
    (entry.absMax : ℝ) / (qScale : ℝ)
  have hall := (allFin_iff _).mp hchk
  apply krawczyk_exists_regular_zero F DF box.centerR ((rInt : ℝ) / (qScale : ℝ)) hδ
    box.matR M hderiv
  · intro i
    have hi := Bool.and_eq_true _ _ |>.mp (hall i)
    have hleZ : 2 * (sumFinQIv fun s => QIv.mul (QIv.point (box.R i s)) (F0v.get s)).absMax ≤ rInt :=
      of_decide_eq_true hi.1
    have hmem : (sumFinQIv fun s => QIv.mul (QIv.point (box.R i s)) (F0v.get s)).mem
        ((box.matR.mulVec (F box.centerR)) i) := by
      dsimp only [Matrix.mulVec, dotProduct, CertBox.matR]
      exact mem_sumFinQIv fun s => QIv.mem_mul (QIv.mem_point (box.R i s)) (hF0 s)
    have habs := QIv.abs_le_absMax hmem
    have hleR : 2 * ((sumFinQIv fun s => QIv.mul (QIv.point (box.R i s)) (F0v.get s)).absMax : ℝ) ≤
        (rInt : ℝ) := by exact_mod_cast hleZ
    have hdiv : ((sumFinQIv fun s => QIv.mul (QIv.point (box.R i s)) (F0v.get s)).absMax : ℝ) /
        (qScale : ℝ) ≤ ((rInt : ℝ) / (qScale : ℝ)) / 2 := by
      have h1 := div_le_div_of_nonneg_right hleR hS.le
      rw [mul_div_assoc] at h1
      linarith
    exact le_trans habs hdiv
  · intro w hw i j
    have hmem_acc : (sumFinQIv fun s => QIv.mul (QIv.point (box.R i s)) ((DFv.get s).get j)).mem
        ((box.matR * DF w) i j) := by
      simp only [Matrix.mul_apply, CertBox.matR]
      exact mem_sumFinQIv fun s => QIv.mem_mul (QIv.mem_point (box.R i s)) (hDF w hw s j)
    have hmem_id : (if i = j then QIv.one else QIv.zero).mem
        ((1 : Matrix (Fin d) (Fin d) ℝ) i j) := by
      simp only [Matrix.one_apply]
      split_ifs
      · exact QIv.mem_one
      · exact QIv.mem_zero
    have hmem_sub := QIv.mem_sub hmem_id hmem_acc
    simpa [Matrix.sub_apply, M] using QIv.abs_le_absMax hmem_sub
  · intro i
    have hi := Bool.and_eq_true _ _ |>.mp (hall i)
    have hleZ : 2 * (sumFinInt fun j =>
        (QIv.sub (if i = j then QIv.one else QIv.zero)
          (sumFinQIv fun s => QIv.mul (QIv.point (box.R i s)) ((DFv.get s).get j))).absMax) ≤
        qScale := of_decide_eq_true hi.2
    rw [sumFinInt_eq_sum] at hleZ
    have hleR : 2 * (∑ j : Fin d,
        ((QIv.sub (if i = j then QIv.one else QIv.zero)
          (sumFinQIv fun s => QIv.mul (QIv.point (box.R i s)) ((DFv.get s).get j))).absMax : ℝ)) ≤
        (qScale : ℝ) := by exact_mod_cast hleZ
    have hsumM : ∑ j : Fin d, M i j =
        (∑ j : Fin d,
          ((QIv.sub (if i = j then QIv.one else QIv.zero)
            (sumFinQIv fun s => QIv.mul (QIv.point (box.R i s)) ((DFv.get s).get j))).absMax : ℝ)) /
        (qScale : ℝ) := by
      dsimp only [M]
      rw [Finset.sum_div]
    rw [hsumM, div_le_iff₀ hS]
    linarith

/-! ### 5. Pure-Kernel Normalized Bimatrix Box Certifier -/

def liftLogitVec {d : ℕ} (U : Vec QIv d) : Vec QIv (d + 1) :=
  Vec.ofFn (Fin.snoc U.get QIv.zero)

def evalBimatrixFVec {d n : ℕ} [NeZero n]
    (A B : Matrix (Fin (d + 1)) (Fin n) ℤ) (lamIv : QIv) (k : ℕ)
    (U : Vec QIv d) : Vec QIv d × Bool :=
  let (P, denP) := softmaxVecWithDen k (liftLogitVec U)
  let BTp := Vec.ofFn fun j : Fin n =>
    QIv.mul lamIv (sumFinQIv fun i => QIv.scaleInt (B i j) (P.get i))
  let (Q, denQ) := softmaxVecWithDen k BTp
  let Aq := Vec.ofFn fun i : Fin (d + 1) =>
    QIv.mul lamIv (sumFinQIv fun j => QIv.scaleInt (A i j) (Q.get j))
  let AqLast := Aq.get (Fin.last d)
  let Fv := Vec.ofFn fun r : Fin d =>
    QIv.sub (U.get r) (QIv.sub (Aq.get r.castSucc) AqLast)
  (Fv, decide (0 < denP) && decide (0 < denQ))

def evalBimatrixDFVec {d n : ℕ} [NeZero n]
    (A B : Matrix (Fin (d + 1)) (Fin n) ℤ) (lamIv : QIv) (k : ℕ)
    (U : Vec QIv d) : Vec (Vec QIv d) d × Bool :=
  let (P, denP) := softmaxVecWithDen k (liftLogitVec U)
  let BTp := Vec.ofFn fun j : Fin n =>
    QIv.mul lamIv (sumFinQIv fun i => QIv.scaleInt (B i j) (P.get i))
  let (Q, denQ) := softmaxVecWithDen k BTp
  let cols : Vec (Vec QIv d) d := Vec.ofFn fun s : Fin d =>
    let ps := P.get s.castSucc
    let dp := Vec.ofFn fun i : Fin (d + 1) =>
      QIv.mul (P.get i) (QIv.sub (if i = s.castSucc then QIv.one else QIv.zero) ps)
    let wq := Vec.ofFn fun j : Fin n =>
      QIv.mul lamIv (sumFinQIv fun i => QIv.scaleInt (B i j) (dp.get i))
    let dotq := sumFinQIv fun j => QIv.mul (Q.get j) (wq.get j)
    let dq := Vec.ofFn fun j : Fin n =>
      QIv.mul (Q.get j) (QIv.sub (wq.get j) dotq)
    let dv := Vec.ofFn fun i : Fin (d + 1) =>
      QIv.mul lamIv (sumFinQIv fun j => QIv.scaleInt (A i j) (dq.get j))
    let dvLast := dv.get (Fin.last d)
    Vec.ofFn fun r : Fin d =>
      QIv.sub (if r = s then QIv.one else QIv.zero) (QIv.sub (dv.get r.castSucc) dvLast)
  let rows : Vec (Vec QIv d) d := Vec.ofFn fun r : Fin d =>
    Vec.ofFn fun s : Fin d => (cols.get s).get r
  (rows, decide (0 < denP) && decide (0 < denQ))

def checkBimatrixBox {d n : ℕ} [NeZero n]
    (A B : Matrix (Fin (d + 1)) (Fin n) ℤ) (lamIv : QIv) (k : ℕ) (rInt : ℤ)
    (box : CertBox d) : Bool :=
  let U0 := Vec.ofFn fun r => QIv.point (box.center r)
  let UB := Vec.ofFn fun r => (⟨box.center r - rInt, box.center r + rInt⟩ : QIv)
  let (F0v, ok0) := evalBimatrixFVec A B lamIv k U0
  let (DFv, okB) := evalBimatrixDFVec A B lamIv k UB
  ok0 && okB && checkKrawczykBounds rInt box.R F0v DFv

def checkBimatrixList {d n : ℕ} [NeZero n]
    (A B : Matrix (Fin (d + 1)) (Fin n) ℤ) (lamNum : ℤ) (lamDen : ℕ) (k : ℕ) (rInt : ℤ)
    (boxes : List (CertBox d)) : Bool :=
  let lamIv := QIv.ofRat lamNum lamDen
  boxes.all (checkBimatrixBox A B lamIv k rInt)

private lemma mem_evalBimatrixPQ {d n : ℕ} [NeZero n]
    (B : Matrix (Fin (d + 1)) (Fin n) ℤ) {lamIv : QIv} {lam : ℝ} (hlam : lamIv.mem lam)
    (k : ℕ) {U : Vec QIv d} {u : Fin d → ℝ} (hU : ∀ r : Fin d, (U.get r).mem (u r))
    (hdenP : 0 < (softmaxVecWithDen k (liftLogitVec U)).2)
    (hdenQ : 0 < (softmaxVecWithDen k (Vec.ofFn fun j : Fin n =>
      QIv.mul lamIv (sumFinQIv fun i =>
        QIv.scaleInt (B i j) ((softmaxVecWithDen k (liftLogitVec U)).1.get i)))).2) :
    (∀ i : Fin (d + 1), ((softmaxVecWithDen k (liftLogitVec U)).1.get i).mem (bimatrixP u i)) ∧
    (∀ j : Fin n,
      ((softmaxVecWithDen k (Vec.ofFn fun j : Fin n =>
        QIv.mul lamIv (sumFinQIv fun i =>
          QIv.scaleInt (B i j) ((softmaxVecWithDen k (liftLogitVec U)).1.get i)))).1.get j).mem
        (bimatrixQ (B.map Int.cast) lam u j)) := by
  have hlift : ∀ i : Fin (d + 1), ((liftLogitVec U).get i).mem (liftLogit u i) := by
    intro i
    unfold liftLogitVec liftLogit
    rw [Vec.get_ofFn]
    refine Fin.lastCases ?_ ?_ i
    · simpa [Fin.snoc_last] using QIv.mem_zero
    · intro r; simpa [Fin.snoc_castSucc] using hU r
  have hP : ∀ i : Fin (d + 1),
      ((softmaxVecWithDen k (liftLogitVec U)).1.get i).mem (bimatrixP u i) := by
    intro i
    have heq := softmaxVecWithDen_eq k (liftLogitVec U)
    rw [heq.1 i]
    exact mem_softmaxQIv k hlift (heq.2 ▸ hdenP) i
  refine ⟨hP, ?_⟩
  set BTp := Vec.ofFn fun j : Fin n =>
    QIv.mul lamIv (sumFinQIv fun i =>
      QIv.scaleInt (B i j) ((softmaxVecWithDen k (liftLogitVec U)).1.get i))
  have hBTp : ∀ j : Fin n,
      (BTp.get j).mem ((lam • (B.map (Int.cast : ℤ → ℝ))ᵀ.mulVec (bimatrixP u)) j) := by
    intro j
    dsimp only [BTp]
    rw [Vec.get_ofFn]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.map_apply]
    exact QIv.mem_mul hlam (mem_sumFinQIv fun i => QIv.mem_scaleInt (B i j) (hP i))
  intro j
  have heq := softmaxVecWithDen_eq k BTp
  rw [heq.1 j]
  exact mem_softmaxQIv k hBTp (heq.2 ▸ hdenQ) j

private lemma mem_evalBimatrixFVec {d n : ℕ} [NeZero n]
    (A B : Matrix (Fin (d + 1)) (Fin n) ℤ) {lamIv : QIv} {lam : ℝ} (hlam : lamIv.mem lam)
    (k : ℕ) {U : Vec QIv d} {u : Fin d → ℝ} (hU : ∀ r : Fin d, (U.get r).mem (u r))
    (hok : (evalBimatrixFVec A B lamIv k U).2 = true) :
    ∀ r : Fin d, ((evalBimatrixFVec A B lamIv k U).1.get r).mem
      (bimatrixF (A.map Int.cast) (B.map Int.cast) lam u r) := by
  unfold evalBimatrixFVec at hok ⊢
  dsimp only at hok ⊢
  rw [Bool.and_eq_true] at hok
  have hdenP : 0 < (softmaxVecWithDen k (liftLogitVec U)).2 := of_decide_eq_true hok.1
  have hdenQ : 0 < (softmaxVecWithDen k (Vec.ofFn fun j : Fin n =>
    QIv.mul lamIv (sumFinQIv fun i =>
      QIv.scaleInt (B i j) ((softmaxVecWithDen k (liftLogitVec U)).1.get i)))).2 :=
    of_decide_eq_true hok.2
  have hQ := (mem_evalBimatrixPQ B hlam k hU hdenP hdenQ).2
  set Q := (softmaxVecWithDen k (Vec.ofFn fun j : Fin n =>
    QIv.mul lamIv (sumFinQIv fun i =>
      QIv.scaleInt (B i j) ((softmaxVecWithDen k (liftLogitVec U)).1.get i)))).1
  set Aq := Vec.ofFn fun i : Fin (d + 1) =>
    QIv.mul lamIv (sumFinQIv fun j => QIv.scaleInt (A i j) (Q.get j))
  have hAq : ∀ i : Fin (d + 1),
      (Aq.get i).mem (lam * (A.map (Int.cast : ℤ → ℝ)).mulVec
        (bimatrixQ (B.map Int.cast) lam u) i) := by
    intro i
    dsimp only [Aq]
    rw [Vec.get_ofFn]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    exact QIv.mem_mul hlam (mem_sumFinQIv fun j => QIv.mem_scaleInt (A i j) (hQ j))
  intro r
  rw [Vec.get_ofFn]
  have hsub := QIv.mem_sub (hU r) (QIv.mem_sub (hAq r.castSucc) (hAq (Fin.last d)))
  convert hsub using 1
  unfold bimatrixF
  ring

private lemma mem_evalBimatrixDFVec {d n : ℕ} [NeZero n]
    (A B : Matrix (Fin (d + 1)) (Fin n) ℤ) {lamIv : QIv} {lam : ℝ} (hlam : lamIv.mem lam)
    (k : ℕ) {U : Vec QIv d} {u : Fin d → ℝ} (hU : ∀ r : Fin d, (U.get r).mem (u r))
    (hok : (evalBimatrixDFVec A B lamIv k U).2 = true) :
    ∀ r s : Fin d, (((evalBimatrixDFVec A B lamIv k U).1.get r).get s).mem
      (bimatrixDF (A.map Int.cast) (B.map Int.cast) lam u r s) := by
  unfold evalBimatrixDFVec at hok ⊢
  dsimp only at hok ⊢
  rw [Bool.and_eq_true] at hok
  have hdenP : 0 < (softmaxVecWithDen k (liftLogitVec U)).2 := of_decide_eq_true hok.1
  have hdenQ : 0 < (softmaxVecWithDen k (Vec.ofFn fun j : Fin n =>
    QIv.mul lamIv (sumFinQIv fun i =>
      QIv.scaleInt (B i j) ((softmaxVecWithDen k (liftLogitVec U)).1.get i)))).2 :=
    of_decide_eq_true hok.2
  have ⟨hP, hQ⟩ := mem_evalBimatrixPQ B hlam k hU hdenP hdenQ
  set P := (softmaxVecWithDen k (liftLogitVec U)).1
  set Q := (softmaxVecWithDen k (Vec.ofFn fun j : Fin n =>
    QIv.mul lamIv (sumFinQIv fun i => QIv.scaleInt (B i j) (P.get i)))).1
  intro r s
  rw [Vec.get_ofFn, Vec.get_ofFn, Vec.get_ofFn, Vec.get_ofFn]
  let p := bimatrixP u
  let q := bimatrixQ (B.map Int.cast) lam u
  set dpV : Vec QIv (d + 1) := Vec.ofFn fun i : Fin (d + 1) =>
    QIv.mul (P.get i) (QIv.sub (if i = s.castSucc then QIv.one else QIv.zero) (P.get s.castSucc))
  let dpR : Fin (d + 1) → ℝ := fun i => p i * ((if i = s.castSucc then 1 else 0) - p s.castSucc)
  have hdp : ∀ i : Fin (d + 1), (dpV.get i).mem (dpR i) := by
    intro i
    dsimp only [dpV]
    rw [Vec.get_ofFn]
    have hdelta : (if i = s.castSucc then QIv.one else QIv.zero).mem
        (if i = s.castSucc then (1 : ℝ) else 0) := by
      split_ifs
      · exact QIv.mem_one
      · exact QIv.mem_zero
    exact QIv.mem_mul (hP i) (QIv.mem_sub hdelta (hP s.castSucc))
  set wqV : Vec QIv n := Vec.ofFn fun j : Fin n =>
    QIv.mul lamIv (sumFinQIv fun i => QIv.scaleInt (B i j) (dpV.get i))
  let wqR : Fin n → ℝ := lam • (B.map (Int.cast : ℤ → ℝ))ᵀ.mulVec dpR
  have hwq : ∀ j : Fin n, (wqV.get j).mem (wqR j) := by
    intro j
    dsimp only [wqV]
    rw [Vec.get_ofFn]
    simp only [wqR, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.map_apply]
    exact QIv.mem_mul hlam (mem_sumFinQIv fun i => QIv.mem_scaleInt (B i j) (hdp i))
  set dqV : Vec QIv n := Vec.ofFn fun j : Fin n =>
    QIv.mul (Q.get j) (QIv.sub (wqV.get j) (sumFinQIv fun k' => QIv.mul (Q.get k') (wqV.get k')))
  let dqR : Fin n → ℝ := (softmaxJac q).mulVec wqR
  have hdq : ∀ j : Fin n, (dqV.get j).mem (dqR j) := by
    intro j
    dsimp only [dqV]
    rw [Vec.get_ofFn]
    dsimp only [dqR]
    rw [softmaxJac_mulVec]
    exact QIv.mem_mul (hQ j) (QIv.mem_sub (hwq j) (mem_sumFinQIv fun k' => QIv.mem_mul (hQ k') (hwq k')))
  set dvV : Vec QIv (d + 1) := Vec.ofFn fun i : Fin (d + 1) =>
    QIv.mul lamIv (sumFinQIv fun j => QIv.scaleInt (A i j) (dqV.get j))
  let dvR : Fin (d + 1) → ℝ := lam • (A.map (Int.cast : ℤ → ℝ)).mulVec dqR
  have hdv : ∀ i : Fin (d + 1), (dvV.get i).mem (dvR i) := by
    intro i
    dsimp only [dvV]
    rw [Vec.get_ofFn]
    simp only [dvR, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply]
    exact QIv.mem_mul hlam (mem_sumFinQIv fun j => QIv.mem_scaleInt (A i j) (hdq j))
  have hdelta : (if r = s then QIv.one else QIv.zero).mem (if r = s then (1 : ℝ) else 0) := by
    split_ifs
    · exact QIv.mem_one
    · exact QIv.mem_zero
  exact QIv.mem_sub hdelta (QIv.mem_sub (hdv r.castSucc) (hdv (Fin.last d)))

/-- **Pure-Kernel Bimatrix Witness Certifier Theorem.** -/
theorem certify_bimatrix_witness {d n : ℕ} [NeZero n]
    (A B : Matrix (Fin (d + 1)) (Fin n) ℤ) (lamNum : ℤ) (lamDen : ℕ) (hlamDen : 0 < lamDen)
    (k : ℕ) (rInt : ℤ) (hr : 0 < rInt) (boxes : List (CertBox d))
    (hboxes : checkBimatrixList A B lamNum lamDen k rInt boxes = true)
    (hdisj : boxesDisjoint rInt boxes = true) :
    ∃ S : Finset ((Fin (d + 1) → ℝ) × (Fin n → ℝ)),
      S.card = boxes.length ∧
      ∀ pq ∈ S, IsRegularLogitQRE (A.map Int.cast) (B.map Int.cast)
        ((lamNum : ℝ) / (lamDen : ℝ)) pq.1 pq.2 := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
  let AR : Matrix (Fin (d + 1)) (Fin n) ℝ := A.map Int.cast
  let BR : Matrix (Fin (d + 1)) (Fin n) ℝ := B.map Int.cast
  let lam : ℝ := (lamNum : ℝ) / (lamDen : ℝ)
  have hlam : (QIv.ofRat lamNum lamDen).mem lam := QIv.mem_ofRat lamNum hlamDen
  let embed : (Fin d → ℝ) → (Fin (d + 1) → ℝ) × (Fin n → ℝ) :=
    fun u => (bimatrixP u, bimatrixQ BR lam u)
  have hinj : Function.Injective embed := fun u1 u2 h =>
    bimatrixP_injective (congrArg Prod.fst h)
  apply finset_of_certified_disjoint_boxes
    (fun pq => IsRegularLogitQRE AR BR lam pq.1 pq.2) embed hinj rInt boxes _ hdisj
  intro box hbox
  have hchk := (List.all_eq_true.mp hboxes) box hbox
  unfold checkBimatrixBox at hchk
  dsimp only at hchk
  rw [Bool.and_eq_true, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨hok0, hokB⟩, hkr⟩
  have hU0 : ∀ r : Fin d, ((Vec.ofFn fun r => QIv.point (box.center r)).get r).mem
      (box.centerR r) := by
    intro r; rw [Vec.get_ofFn]; exact QIv.mem_point (box.center r)
  have hUB : ∀ w ∈ closedBox box.centerR ((rInt : ℝ) / (qScale : ℝ)),
      ∀ r : Fin d, ((Vec.ofFn fun r => (⟨box.center r - rInt, box.center r + rInt⟩ : QIv)).get r).mem
        (w r) := by
    intro w hw r
    rw [Vec.get_ofFn]
    have hwr := abs_le.mp (hw r)
    unfold QIv.mem CertBox.centerR at *
    push_cast
    rw [sub_div, add_div]
    exact ⟨by linarith, by linarith⟩
  have hF0 := mem_evalBimatrixFVec A B hlam k hU0 hok0
  have hDF : ∀ w ∈ closedBox box.centerR ((rInt : ℝ) / (qScale : ℝ)), ∀ i j : Fin d,
      (((evalBimatrixDFVec A B (QIv.ofRat lamNum lamDen) k
        (Vec.ofFn fun r => ⟨box.center r - rInt, box.center r + rInt⟩)).1.get i).get j).mem
        (bimatrixDF AR BR lam w i j) :=
    fun w hw i j => mem_evalBimatrixDFVec A B hlam k (hUB w hw) hokB i j
  obtain ⟨u, hu_box, hu_F, hu_DF⟩ := krawczyk_of_checkKrawczykBounds
    (bimatrixF AR BR lam) (bimatrixDF AR BR lam) rInt hr box _ _
    (fun w _ i j => hasDerivAt_bimatrixF AR BR lam w i j) hF0 hDF hkr
  exact ⟨u, hu_box, bimatrix_zero_to_regular_qre AR BR lam u hu_F hu_DF⟩

/-! ### 6. Pure-Kernel Unnormalized Exponential Fixed-Point Certifier -/

/-- Evaluate `exp` componentwise on a `Vec QIv m`, returning `(expVec, allOk)`. -/
def expAnyVecWithOk {m : ℕ} (k : ℕ) (U : Vec QIv m) : Vec QIv m × Bool :=
  let pairs := Vec.ofFn fun i : Fin m => QIv.expAnyWithOk k (U.get i)
  (pairs.map Prod.fst, allFin m fun i => (pairs.get i).2)

lemma mem_expAnyVec {m : ℕ} (k : ℕ) {U : Vec QIv m} {u : Fin m → ℝ}
    (hU : ∀ i : Fin m, (U.get i).mem (u i))
    (hok : (expAnyVecWithOk k U).2 = true) (i : Fin m) :
    ((expAnyVecWithOk k U).1.get i).mem (Real.exp (u i)) := by
  unfold expAnyVecWithOk at hok ⊢
  dsimp only at hok ⊢
  have hi := (allFin_iff _).mp hok i
  rw [Vec.get_ofFn] at hi
  rw [Vec.get_map, Vec.get_ofFn]
  exact QIv.mem_expAny k (hU i) hi

/-- Evaluate `unnormF (scale • A) (scale • B)` enclosure on `U : Vec QIv m`. -/
def evalUnnormFVec {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) ℤ) (scaleIv : QIv) (k : ℕ)
    (U : Vec QIv m) : Vec QIv m × Bool :=
  let (X, okX) := expAnyVecWithOk k U
  let BTx := Vec.ofFn fun j : Fin n =>
    QIv.mul scaleIv (sumFinQIv fun i => QIv.scaleInt (B i j) (X.get i))
  let (Y, okY) := expAnyVecWithOk k BTx
  let Ay := Vec.ofFn fun i : Fin m =>
    QIv.mul scaleIv (sumFinQIv fun j => QIv.scaleInt (A i j) (Y.get j))
  let Fv := Vec.ofFn fun i : Fin m => QIv.sub (U.get i) (Ay.get i)
  (Fv, okX && okY)

/-- Evaluate `unnormDF (scale • A) (scale • B)` enclosure on `U : Vec QIv m`. -/
def evalUnnormDFVec {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) ℤ) (scaleIv : QIv) (k : ℕ)
    (U : Vec QIv m) : Vec (Vec QIv m) m × Bool :=
  let (X, okX) := expAnyVecWithOk k U
  let BTx := Vec.ofFn fun j : Fin n =>
    QIv.mul scaleIv (sumFinQIv fun i => QIv.scaleInt (B i j) (X.get i))
  let (Y, okY) := expAnyVecWithOk k BTx
  let scale2 := QIv.mul scaleIv scaleIv
  let rows : Vec (Vec QIv m) m := Vec.ofFn fun i : Fin m =>
    Vec.ofFn fun l : Fin m =>
      let s := sumFinQIv fun j : Fin n => QIv.scaleInt (A i j * B l j) (Y.get j)
      let term := QIv.mul (QIv.mul scale2 s) (X.get l)
      QIv.sub (if i = l then QIv.one else QIv.zero) term
  (rows, okX && okY)

def checkUnnormBox {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) ℤ) (scaleIv : QIv) (k : ℕ) (rInt : ℤ)
    (box : CertBox m) : Bool :=
  let U0 := Vec.ofFn fun r => QIv.point (box.center r)
  let UB := Vec.ofFn fun r => (⟨box.center r - rInt, box.center r + rInt⟩ : QIv)
  let (F0v, ok0) := evalUnnormFVec A B scaleIv k U0
  let (DFv, okB) := evalUnnormDFVec A B scaleIv k UB
  ok0 && okB && checkKrawczykBounds rInt box.R F0v DFv

def checkUnnormList {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) ℤ) (scaleNum : ℤ) (scaleDen : ℕ) (k : ℕ) (rInt : ℤ)
    (boxes : List (CertBox m)) : Bool :=
  let scaleIv := QIv.ofRat scaleNum scaleDen
  boxes.all (checkUnnormBox A B scaleIv k rInt)

private lemma mem_evalUnnormXY {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) ℤ) {scaleIv : QIv} {sc : ℝ} (hsc : scaleIv.mem sc)
    (k : ℕ) {U : Vec QIv m} {u : Fin m → ℝ} (hU : ∀ i : Fin m, (U.get i).mem (u i))
    (hokX : (expAnyVecWithOk k U).2 = true)
    (hokY : (expAnyVecWithOk k (Vec.ofFn fun j : Fin n =>
      QIv.mul scaleIv (sumFinQIv fun i => QIv.scaleInt (B i j) ((expAnyVecWithOk k U).1.get i)))).2 = true) :
    (∀ i : Fin m, ((expAnyVecWithOk k U).1.get i).mem (Real.exp (u i))) ∧
    (∀ j : Fin n,
      ((expAnyVecWithOk k (Vec.ofFn fun j : Fin n =>
        QIv.mul scaleIv (sumFinQIv fun i =>
          QIv.scaleInt (B i j) ((expAnyVecWithOk k U).1.get i)))).1.get j).mem
        (unnormY (sc • B.map (Int.cast : ℤ → ℝ)) u j)) := by
  have hX : ∀ i : Fin m, ((expAnyVecWithOk k U).1.get i).mem (Real.exp (u i)) :=
    fun i => mem_expAnyVec k hU hokX i
  refine ⟨hX, ?_⟩
  set BTx := Vec.ofFn fun j : Fin n =>
    QIv.mul scaleIv (sumFinQIv fun i => QIv.scaleInt (B i j) ((expAnyVecWithOk k U).1.get i))
  have hBTx : ∀ j : Fin n,
      (BTx.get j).mem ((sc • B.map (Int.cast : ℤ → ℝ))ᵀ.mulVec (fun i => Real.exp (u i)) j) := by
    intro j
    dsimp only [BTx]
    rw [Vec.get_ofFn]
    have heq : (sc • B.map (Int.cast : ℤ → ℝ))ᵀ.mulVec (fun i => Real.exp (u i)) j =
        sc * ∑ i : Fin m, (B i j : ℝ) * Real.exp (u i) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.map_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [heq]
    exact QIv.mem_mul hsc (mem_sumFinQIv fun i => QIv.mem_scaleInt (B i j) (hX i))
  intro j
  exact mem_expAnyVec k hBTx hokY j

private lemma mem_evalUnnormFVec {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) ℤ) {scaleIv : QIv} {sc : ℝ} (hsc : scaleIv.mem sc)
    (k : ℕ) {U : Vec QIv m} {u : Fin m → ℝ} (hU : ∀ i : Fin m, (U.get i).mem (u i))
    (hok : (evalUnnormFVec A B scaleIv k U).2 = true) :
    ∀ i : Fin m, ((evalUnnormFVec A B scaleIv k U).1.get i).mem
      (unnormF (sc • A.map (Int.cast : ℤ → ℝ)) (sc • B.map (Int.cast : ℤ → ℝ)) u i) := by
  unfold evalUnnormFVec at hok ⊢
  dsimp only at hok ⊢
  rw [Bool.and_eq_true] at hok
  have hY := (mem_evalUnnormXY B hsc k hU hok.1 hok.2).2
  intro i
  rw [Vec.get_ofFn, Vec.get_ofFn]
  have hAy : (sc • A.map (Int.cast : ℤ → ℝ)).mulVec
      (unnormY (sc • B.map (Int.cast : ℤ → ℝ)) u) i =
      sc * ∑ j : Fin n, (A i j : ℝ) * unnormY (sc • B.map (Int.cast : ℤ → ℝ)) u j := by
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  unfold unnormF
  rw [hAy]
  exact QIv.mem_sub (hU i) (QIv.mem_mul hsc (mem_sumFinQIv fun j => QIv.mem_scaleInt (A i j) (hY j)))

private lemma mem_evalUnnormDFVec {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) ℤ) {scaleIv : QIv} {sc : ℝ} (hsc : scaleIv.mem sc)
    (k : ℕ) {U : Vec QIv m} {u : Fin m → ℝ} (hU : ∀ i : Fin m, (U.get i).mem (u i))
    (hok : (evalUnnormDFVec A B scaleIv k U).2 = true) :
    ∀ i l : Fin m, (((evalUnnormDFVec A B scaleIv k U).1.get i).get l).mem
      (unnormDF (sc • A.map (Int.cast : ℤ → ℝ)) (sc • B.map (Int.cast : ℤ → ℝ)) u i l) := by
  unfold evalUnnormDFVec at hok ⊢
  dsimp only at hok ⊢
  rw [Bool.and_eq_true] at hok
  have ⟨hX, hY⟩ := mem_evalUnnormXY B hsc k hU hok.1 hok.2
  intro i l
  rw [Vec.get_ofFn, Vec.get_ofFn]
  have hdelta : (if i = l then QIv.one else QIv.zero).mem (if i = l then (1 : ℝ) else 0) := by
    split_ifs
    · exact QIv.mem_one
    · exact QIv.mem_zero
  have hterm_eq :
      (∑ j : Fin n, (sc • A.map (Int.cast : ℤ → ℝ)) i j *
        unnormY (sc • B.map (Int.cast : ℤ → ℝ)) u j *
        (sc • B.map (Int.cast : ℤ → ℝ)) l j) * Real.exp (u l) =
      (sc * sc * ∑ j : Fin n, ((A i j * B l j : ℤ) : ℝ) *
        unnormY (sc • B.map (Int.cast : ℤ → ℝ)) u j) * Real.exp (u l) := by
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Int.cast_mul]
    ring
  unfold unnormDF
  rw [hterm_eq]
  refine QIv.mem_sub hdelta (QIv.mem_mul (QIv.mem_mul (QIv.mem_mul hsc hsc) ?_) (hX l))
  exact mem_sumFinQIv fun j => QIv.mem_scaleInt (A i j * B l j) (hY j)

/-- **Pure-Kernel Unnormalized Exponential Fixed-Point Certifier Theorem.** -/
theorem certify_unnorm_witness {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) ℤ) (scaleNum : ℤ) (scaleDen : ℕ) (hDen : 0 < scaleDen)
    (k : ℕ) (rInt : ℤ) (hr : 0 < rInt) (boxes : List (CertBox m))
    (hboxes : checkUnnormList A B scaleNum scaleDen k rInt boxes = true)
    (hdisj : boxesDisjoint rInt boxes = true) :
    ∃ S : Finset (Fin m → ℝ),
      S.card = boxes.length ∧
      ∀ u ∈ S, IsRegularUnnormFP
        (((scaleNum : ℝ) / (scaleDen : ℝ)) • A.map (Int.cast : ℤ → ℝ))
        (((scaleNum : ℝ) / (scaleDen : ℝ)) • B.map (Int.cast : ℤ → ℝ)) u := by
  let sc : ℝ := (scaleNum : ℝ) / (scaleDen : ℝ)
  let AR : Matrix (Fin m) (Fin n) ℝ := sc • A.map Int.cast
  let BR : Matrix (Fin m) (Fin n) ℝ := sc • B.map Int.cast
  have hsc : (QIv.ofRat scaleNum scaleDen).mem sc := QIv.mem_ofRat scaleNum hDen
  apply finset_of_certified_disjoint_boxes
    (fun u => IsRegularUnnormFP AR BR u) id Function.injective_id rInt boxes _ hdisj
  intro box hbox
  have hchk := (List.all_eq_true.mp hboxes) box hbox
  unfold checkUnnormBox at hchk
  dsimp only at hchk
  rw [Bool.and_eq_true, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨hok0, hokB⟩, hkr⟩
  have hU0 : ∀ r : Fin m, ((Vec.ofFn fun r => QIv.point (box.center r)).get r).mem
      (box.centerR r) := by
    intro r; rw [Vec.get_ofFn]; exact QIv.mem_point (box.center r)
  have hUB : ∀ w ∈ closedBox box.centerR ((rInt : ℝ) / (qScale : ℝ)),
      ∀ r : Fin m, ((Vec.ofFn fun r => (⟨box.center r - rInt, box.center r + rInt⟩ : QIv)).get r).mem
        (w r) := by
    intro w hw r
    rw [Vec.get_ofFn]
    have hwr := abs_le.mp (hw r)
    unfold QIv.mem CertBox.centerR at *
    push_cast
    rw [sub_div, add_div]
    exact ⟨by linarith, by linarith⟩
  have hF0 := mem_evalUnnormFVec A B hsc k hU0 hok0
  have hDF : ∀ w ∈ closedBox box.centerR ((rInt : ℝ) / (qScale : ℝ)), ∀ i j : Fin m,
      (((evalUnnormDFVec A B (QIv.ofRat scaleNum scaleDen) k
        (Vec.ofFn fun r => ⟨box.center r - rInt, box.center r + rInt⟩)).1.get i).get j).mem
        (unnormDF AR BR w i j) :=
    fun w hw i j => mem_evalUnnormDFVec A B hsc k (hUB w hw) hokB i j
  exact krawczyk_of_checkKrawczykBounds
    (unnormF AR BR) (unnormDF AR BR) rInt hr box _ _
    (fun w _ i j => hasDerivAt_unnormF AR BR w i j) hF0 hDF hkr

end LogitQRE2
