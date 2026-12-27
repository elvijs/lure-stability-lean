module

public import LureStability.SmallGain
public import LureStability.StandardCircleCriterion

/-!
# Two properties of `S_C(G)`: Lemmas 3.2.18 and 3.2.19

* Lemma 3.2.18 (p. 40; proof on p. 202): `LinearSystem.isOpen_stabilizingFeedback`, `S_C(G)` is
  open.
* Lemma 3.2.19 (p. 40; proof on pp. 201–202):
  `BoundedRealLemma.negDef_subset_stabilizingFeedback_iff`,
  `𝕄 := {K ∈ ℂ^{m×m} : K + K* negative definite} ⊆ S_C(G)` exactly when `G` is positive real.

Lemma 3.2.18 follows the thesis. For `K ∈ S_C(G)`, `A_K` is Schur stable, so `G^K` is bounded on
`|z| > 1` (`LinearSystem.exists_norm_transferFunction_le_of_schurStable`: `G^K` is continuous on
`|z| ≥ 1` and tends to `D_K` at infinity). Lemma 3.2.7 then gives a ball around `K` in `S_C(G)`.

Lemma 3.2.19 follows the thesis's appendix proof, in three steps.

* `𝕄 = ⋃_{r > 0} B_C(−rI, r)`. By `‖(K + rI)x‖² = ‖Kx‖² + 2r Re ⟪x, Kx⟫ + r²‖x‖²`
  (`norm_add_smul_one_apply_sq`), `‖K + rI‖ < r` gives `Re ⟪x, Kx⟫ < 0` for `x ≠ 0`
  (`ball_neg_smul_one_subset_negDef`). Conversely, if `Re ⟪x, Kx⟫ ≤ −c‖x‖²` with `c > 0`, then
  `r := ‖K‖²/c + c` has `‖K + rI‖ ≤ r − c/2` (`exists_mem_ball_neg_smul_one`). Such a `c`
  exists because the unit sphere is compact (`exists_re_inner_le_neg_mul_norm_sq`).
* `G` is positive real exactly when `I + 2rG` is for every `r > 0`
  (`isPositiveReal_iff_forall_one_add_smul`).
* `B_C(−rI, r) ⊆ S_C(G)` exactly when `I + 2rG` is positive real. By Lemma 3.2.7,
  `B_C(−rI, r) ⊆ S_C(G)` exactly when `−rI ∈ S_C(G)` and `‖G^{−rI}‖_H∞ ≤ 1/r`. By Lemma 3.2.10
  for the loop-shifted system with `ℓ = r`, the latter is positive realness of
  `I + 2rG^{−rI + rI} = I + 2rG` (`LinearSystem.isPositiveReal_one_add_smul_of_ball_subset`).
  Conversely, positive realness of `I + 2rG` makes `I + rD` invertible, so `−rI ∈ A_C(D)`, and
  Lemma 3.2.2 makes `A_{−rI}` Schur stable
  (`BoundedRealLemma.ball_subset_stabilizingFeedback_of_isPositiveReal_one_add_smul`).

Deviation: Lemma 3.2.19 assumes `(A, B, C, D)` stabilizable and detectable, and the bounded real
lemma is a named hypothesis. The thesis states the lemma for a rational `G`, and its `S_C(G)` sees
only `G`. Lean's `S_C(G)` asks `A_K` to be Schur stable, which `G` does not see; for stabilizable
and detectable systems the two agree, by Lemma 3.2.2. Without the assumption the "if" direction
fails: for `A = 2` and `B = C = D = 0`, `G = 0` is positive real but `S_C(G)` is empty. The "only
if" direction needs no assumption.
-/

@[expose] public section

open Filter Matrix RCLike Topology
open scoped ComplexOrder ENNReal InnerProductSpace Matrix.Norms.L2Operator

namespace LureStability

variable {𝕜 : Type*} [RCLike 𝕜] {m n p : ℕ}

/-! ### Lemma 3.2.18 -/

namespace LinearSystem

/-- A Schur stable system has a bounded transfer function on `|z| ≥ 1`: `G` is continuous there,
and `G(z) → D` as `|z| → ∞`. -/
theorem exists_norm_transferFunction_le_of_schurStable (T : LinearSystem ℂ m n p)
    (hA : SchurStable T.A) : ∃ c, ∀ z : ℂ, 1 ≤ ‖z‖ → ‖T.transferFunction z‖ ≤ c := by
  have hcont : ContinuousOn T.transferFunction {z : ℂ | 1 ≤ ‖z‖} := fun z hz ↦
    (T.continuousAt_transferFunction (isUnit_iff_ne_zero.mpr
      (schurStable_iff_det.mp hA z hz))).continuousWithinAt
  -- Outside a bounded set, `‖G(z)‖ < ‖D‖ + 1`; the rest of `|z| ≥ 1` is compact.
  have hev : ∀ᶠ z in Bornology.cobounded ℂ, ‖T.transferFunction z‖ < ‖T.D‖ + 1 :=
    T.tendsto_transferFunction_cobounded.norm.eventually (gt_mem_nhds (lt_add_one _))
  have hFc : IsClosed ({z : ℂ | 1 ≤ ‖z‖} ∩
      (fun z ↦ ‖T.transferFunction z‖) ⁻¹' Set.Ici (‖T.D‖ + 1)) :=
    hcont.norm.preimage_isClosed_of_isClosed (isClosed_le continuous_const continuous_norm)
      isClosed_Ici
  have hFb : Bornology.IsBounded ({z : ℂ | 1 ≤ ‖z‖} ∩
      (fun z ↦ ‖T.transferFunction z‖) ⁻¹' Set.Ici (‖T.D‖ + 1)) := by
    refine (Bornology.isBounded_compl_iff.mpr (Bornology.isCobounded_def.mpr hev)).subset ?_
    intro z hz
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
    exact hz.2
  obtain ⟨c, hc⟩ := (Metric.isCompact_of_isClosed_isBounded hFc hFb).exists_bound_of_continuousOn
    (hcont.mono Set.inter_subset_left)
  refine ⟨max c (‖T.D‖ + 1), fun z hz ↦ ?_⟩
  by_cases hzD : ‖T.D‖ + 1 ≤ ‖T.transferFunction z‖
  · exact (hc z ⟨hz, hzD⟩).trans (le_max_left _ _)
  · exact (not_le.mp hzD).le.trans (le_max_right _ _)

/-- Lemma 3.2.18: `S_C(G)` is open. For `K ∈ S_C(G)`, `A_K` is Schur stable, so `‖G^K(z)‖ ≤ c` on
`|z| > 1` for some `c ≥ 1`, and Lemma 3.2.7 gives `B_C(K, 1/c) ⊆ S_C(G)`. -/
theorem isOpen_stabilizingFeedback (S : LinearSystem 𝕜 m n p) : IsOpen S.stabilizingFeedback := by
  refine Metric.isOpen_iff.mpr fun K hK ↦ ?_
  obtain ⟨c, hc⟩ := (S.complexify.loopShift K).exists_norm_transferFunction_le_of_schurStable
    (mem_stabilizingFeedback.mp hK).2
  have hc1 : 0 < max c 1 := lt_max_of_lt_right one_pos
  refine ⟨1 / max c 1, one_div_pos.mpr hc1,
    (S.ball_subset_stabilizingFeedback_iff_hInfNorm_le K (one_div_pos.mpr hc1)).mpr ⟨hK, ?_⟩⟩
  rw [one_div_one_div, hInfNorm_le_ofReal_iff hc1.le]
  exact fun z hz ↦ (hc z hz.le).trans (le_max_left _ _)

end LinearSystem

/-! ### The set `𝕄` -/

/-- `Re ⟪x, (M* + M)x⟫ = 2 Re ⟪x, Mx⟫`. -/
theorem re_inner_conjTranspose_add (M : Matrix (Fin m) (Fin m) ℂ)
    (x : EuclideanSpace ℂ (Fin m)) :
    re ⟪x, toEuclideanLin (Mᴴ + M) x⟫_ℂ = 2 * re ⟪x, toEuclideanLin M x⟫_ℂ := by
  rw [map_add, LinearMap.add_apply, inner_add_right, map_add,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right, inner_re_symm]
  ring

/-- `⟪x, Mx⟫ = x* M x`. -/
theorem inner_toEuclideanLin_eq_dotProduct (M : Matrix (Fin m) (Fin m) ℂ)
    (x : EuclideanSpace ℂ (Fin m)) :
    ⟪x, toEuclideanLin M x⟫_ℂ = star x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply, WithLp.ofLp_toLp, dotProduct_comm]

/-- `‖(K + rI)x‖² = ‖Kx‖² + 2r Re ⟪x, Kx⟫ + r²‖x‖²` for real `r`. -/
theorem norm_add_smul_one_apply_sq (K : Matrix (Fin m) (Fin m) ℂ) (r : ℝ)
    (x : EuclideanSpace ℂ (Fin m)) :
    ‖toEuclideanLin (K + (r : ℂ) • 1) x‖ ^ 2 =
      ‖toEuclideanLin K x‖ ^ 2 + 2 * r * re ⟪x, toEuclideanLin K x⟫_ℂ + r ^ 2 * ‖x‖ ^ 2 := by
  have h1 : toEuclideanLin (K + (r : ℂ) • 1) x = toEuclideanLin K x + (r : ℂ) • x := by
    rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, toLpLin_one,
      LinearMap.id_apply]
  have h2 : re ⟪toEuclideanLin K x, (r : ℂ) • x⟫_ℂ = r * re ⟪x, toEuclideanLin K x⟫_ℂ := by
    rw [inner_smul_right, inner_re_symm, RCLike.re_to_complex, RCLike.re_to_complex,
      Complex.re_ofReal_mul]
  have h3 : ‖(r : ℂ) • x‖ ^ 2 = r ^ 2 * ‖x‖ ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [h1, norm_add_sq (𝕜 := ℂ), h2, h3]
  ring

/-- `K + K*` is negative definite exactly when `Re ⟪x, Kx⟫ < 0` for every `x ≠ 0`. -/
theorem posDef_neg_add_conjTranspose_iff (K : Matrix (Fin m) (Fin m) ℂ) :
    (-(K + Kᴴ)).PosDef ↔
      ∀ x : EuclideanSpace ℂ (Fin m), x ≠ 0 → re ⟪x, toEuclideanLin K x⟫_ℂ < 0 := by
  have hP : -(K + Kᴴ) = (-K)ᴴ + -K := by
    rw [conjTranspose_neg]
    abel
  have key (x : EuclideanSpace ℂ (Fin m)) :
      re ⟪x, toEuclideanLin (-(K + Kᴴ)) x⟫_ℂ = -(2 * re ⟪x, toEuclideanLin K x⟫_ℂ) := by
    rw [hP, re_inner_conjTranspose_add, map_neg, LinearMap.neg_apply, inner_neg_right, map_neg,
      mul_neg]
  constructor
  · intro h x hx
    have hx' : x.ofLp ≠ 0 := fun h0 ↦ hx ((WithLp.ofLp_eq_zero 2).mp h0)
    have h1 := h.dotProduct_mulVec_pos hx'
    rw [← inner_toEuclideanLin_eq_dotProduct] at h1
    have h2 := (Complex.pos_iff.mp h1).1
    rw [← RCLike.re_to_complex, key] at h2
    linarith
  · intro h
    have hpsd : (-(K + Kᴴ)).PosSemidef := by
      rw [hP]
      refine (posSemidef_conjTranspose_add_iff (-K)).mpr fun x ↦ ?_
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      · rw [map_neg, LinearMap.neg_apply, inner_neg_right, map_neg]
        linarith [h x hx]
    refine hpsd.posDef_iff_det_ne_zero.mpr fun hdet ↦ ?_
    obtain ⟨x, hx, hPx⟩ := exists_ne_zero_toEuclideanLin_eq_zero hdet
    have h1 := key x
    rw [hPx, inner_zero_right, map_zero] at h1
    linarith [h x hx]

/-- `B_C(−rI, r) ⊆ 𝕄`: if `‖K + rI‖ < r`, then `Re ⟪x, Kx⟫ < 0` for every `x ≠ 0`. -/
theorem ball_neg_smul_one_subset_negDef {r : ℝ} (hr : 0 < r) :
    Metric.ball (-((r : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ))) r ⊆
      {K : Matrix (Fin m) (Fin m) ℂ | (-(K + Kᴴ)).PosDef} := by
  intro K hK
  rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] at hK
  refine (posDef_neg_add_conjTranspose_iff K).mpr fun x hx ↦ ?_
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h1 : ‖toEuclideanLin (K + (r : ℂ) • 1) x‖ < r * ‖x‖ :=
    (norm_toEuclideanLin_apply_le _ x).trans_lt (mul_lt_mul_of_pos_right hK hx0)
  have h2 := pow_lt_pow_left₀ h1 (norm_nonneg _) two_ne_zero
  rw [norm_add_smul_one_apply_sq, mul_pow] at h2
  nlinarith [sq_nonneg ‖toEuclideanLin K x‖]

/-- If `Re ⟪x, Kx⟫ < 0` for every `x ≠ 0`, then `Re ⟪x, Kx⟫ ≤ −c‖x‖²` for some `c > 0`: the
maximum of `Re ⟪u, Ku⟫` over the compact unit sphere is negative. -/
theorem exists_re_inner_le_neg_mul_norm_sq {K : Matrix (Fin m) (Fin m) ℂ}
    (hK : ∀ x : EuclideanSpace ℂ (Fin m), x ≠ 0 → re ⟪x, toEuclideanLin K x⟫_ℂ < 0) :
    ∃ c > 0, ∀ x : EuclideanSpace ℂ (Fin m), re ⟪x, toEuclideanLin K x⟫_ℂ ≤ -(c * ‖x‖ ^ 2) := by
  have hq : Continuous fun x : EuclideanSpace ℂ (Fin m) ↦ re ⟪x, toEuclideanLin K x⟫_ℂ :=
    RCLike.continuous_re.comp
      (continuous_id.inner (LinearMap.continuous_of_finiteDimensional (toEuclideanLin K)))
  -- For `x ≠ 0`, `u := ‖x‖⁻¹ x` is a unit vector with `Re ⟪u, Ku⟫ = ‖x‖⁻² Re ⟪x, Kx⟫`.
  have hscale (x : EuclideanSpace ℂ (Fin m)) (hx : x ≠ 0) :
      ((‖x‖⁻¹ : ℝ) : ℂ) • x ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1 ∧
        re ⟪((‖x‖⁻¹ : ℝ) : ℂ) • x, toEuclideanLin K (((‖x‖⁻¹ : ℝ) : ℂ) • x)⟫_ℂ =
          ‖x‖⁻¹ ^ 2 * re ⟪x, toEuclideanLin K x⟫_ℂ := by
    refine ⟨?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    · rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
        ← Complex.ofReal_mul, RCLike.re_to_complex, RCLike.re_to_complex, Complex.re_ofReal_mul]
      ring
  rcases (Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1).eq_empty_or_nonempty with he | hne
  · -- With no unit vectors, every `x` is `0`.
    refine ⟨1, one_pos, fun x ↦ ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have h := (hscale x hx).1
      rw [he] at h
      exact absurd h (Set.notMem_empty _)
  · obtain ⟨u, hu, hmax⟩ := (isCompact_sphere 0 1).exists_isMaxOn hne hq.continuousOn
    have hu0 : u ≠ 0 := fun h ↦ by
      rw [h, mem_sphere_zero_iff_norm, norm_zero] at hu
      exact zero_ne_one hu
    refine ⟨-re ⟪u, toEuclideanLin K u⟫_ℂ, by linarith [hK u hu0], fun x ↦ ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · obtain ⟨hmem, hq'⟩ := hscale x hx
      have h1 : re ⟪((‖x‖⁻¹ : ℝ) : ℂ) • x, toEuclideanLin K (((‖x‖⁻¹ : ℝ) : ℂ) • x)⟫_ℂ ≤
          re ⟪u, toEuclideanLin K u⟫_ℂ := isMaxOn_iff.mp hmax _ hmem
      rw [hq'] at h1
      have hx2 : ‖x‖ ^ 2 * ‖x‖⁻¹ ^ 2 = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_pow]
      calc re ⟪x, toEuclideanLin K x⟫_ℂ
          = ‖x‖ ^ 2 * (‖x‖⁻¹ ^ 2 * re ⟪x, toEuclideanLin K x⟫_ℂ) := by
            rw [← mul_assoc, hx2, one_mul]
        _ ≤ ‖x‖ ^ 2 * re ⟪u, toEuclideanLin K u⟫_ℂ := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = -(-re ⟪u, toEuclideanLin K u⟫_ℂ * ‖x‖ ^ 2) := by ring

/-- `𝕄 ⊆ ⋃_{r > 0} B_C(−rI, r)`: if `K + K*` is negative definite, then `‖K + rI‖ < r` for some
`r > 0`. If `Re ⟪x, Kx⟫ ≤ −c‖x‖²`, then `r := ‖K‖²/c + c` has `‖K + rI‖ ≤ r − c/2`. -/
theorem exists_mem_ball_neg_smul_one {K : Matrix (Fin m) (Fin m) ℂ} (hK : (-(K + Kᴴ)).PosDef) :
    ∃ r : ℝ, 0 < r ∧ K ∈ Metric.ball (-((r : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ))) r := by
  obtain ⟨c, hc, hcK⟩ :=
    exists_re_inner_le_neg_mul_norm_sq ((posDef_neg_add_conjTranspose_iff K).mp hK)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ‖K‖ ^ 2 / c + c := ⟨_, rfl⟩
  have hKc : 0 ≤ ‖K‖ ^ 2 / c := div_nonneg (sq_nonneg _) hc.le
  have hr0 : 0 < r := by rw [hr]; linarith
  have hrc : r * c = ‖K‖ ^ 2 + c ^ 2 := by
    rw [hr, add_mul, div_mul_cancel₀ _ hc.ne']
    ring
  have hs : 0 ≤ r - c / 2 := by rw [hr]; linarith
  refine ⟨r, hr0, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add]
  refine lt_of_le_of_lt ((l2_opNorm_le_iff _ hs).mpr fun x ↦ ?_) (by linarith)
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hs (norm_nonneg _)), norm_add_smul_one_apply_sq,
    mul_pow]
  have h1 : ‖toEuclideanLin K x‖ ^ 2 ≤ ‖K‖ ^ 2 * ‖x‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_apply_le K x) 2
  have h2 := mul_le_mul_of_nonneg_left (hcK x) (by linarith : (0 : ℝ) ≤ 2 * r)
  have h3 : r * c * ‖x‖ ^ 2 = ‖K‖ ^ 2 * ‖x‖ ^ 2 + c ^ 2 * ‖x‖ ^ 2 := by rw [hrc]; ring
  nlinarith [mul_nonneg (sq_nonneg c) (sq_nonneg ‖x‖)]

/-! ### Positive realness of `I + 2rG` -/

/-- `Re ⟪x, (I + cM)x⟫ = ‖x‖² + c Re ⟪x, Mx⟫` for real `c`. -/
theorem re_inner_one_add_smul (M : Matrix (Fin m) (Fin m) ℂ) (c : ℝ)
    (x : EuclideanSpace ℂ (Fin m)) :
    re ⟪x, toEuclideanLin (1 + (c : ℂ) • M) x⟫_ℂ =
      ‖x‖ ^ 2 + c * re ⟪x, toEuclideanLin M x⟫_ℂ := by
  rw [map_add, map_smul, toLpLin_one, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, inner_add_right, inner_smul_right, map_add, inner_self_eq_norm_sq,
    RCLike.re_to_complex, RCLike.re_to_complex, Complex.re_ofReal_mul]

/-- `G` is positive real exactly when `I + 2rG` is positive real for every `r > 0`. -/
theorem isPositiveReal_iff_forall_one_add_smul (G : ℂ → Matrix (Fin m) (Fin m) ℂ) :
    IsPositiveReal G ↔ ∀ r : ℝ, 0 < r → IsPositiveReal fun z ↦ 1 + (2 * (r : ℂ)) • G z := by
  have h2r (r : ℝ) : 2 * (r : ℂ) = ((2 * r : ℝ) : ℂ) := by push_cast; ring
  simp only [IsPositiveReal, posSemidef_conjTranspose_add_iff, h2r, re_inner_one_add_smul]
  constructor
  · intro h r hr z hz x
    nlinarith [h z hz x, sq_nonneg ‖x‖, mul_nonneg hr.le (h z hz x)]
  · intro h z hz x
    by_contra hneg
    rw [not_le] at hneg
    -- With `Re ⟪x, G(z)x⟫ = −a < 0`, take `r := (‖x‖² + 1)/(2a)`.
    obtain ⟨a, ha⟩ : ∃ a, re ⟪x, toEuclideanLin (G z) x⟫_ℂ = -a :=
      ⟨-re ⟪x, toEuclideanLin (G z) x⟫_ℂ, by ring⟩
    have ha0 : 0 < a := by linarith
    have h1 := h ((‖x‖ ^ 2 + 1) / (2 * a)) (div_pos (by positivity) (by linarith)) z hz x
    rw [ha] at h1
    have h2 : (‖x‖ ^ 2 + 1) / (2 * a) * (2 * a) = ‖x‖ ^ 2 + 1 :=
      div_mul_cancel₀ _ (mul_pos two_pos ha0).ne'
    nlinarith [h1, h2]

namespace LinearSystem

/-- The "only if" direction of Lemma 3.2.19 for one ball: if `B_C(−rI, r) ⊆ S_C(G)`, then
`I + 2rG` is positive real. Lemma 3.2.7 gives `‖G^{−rI}‖_H∞ ≤ 1/r`, and Lemma 3.2.10 for the
loop-shifted system with `ℓ = r` turns this into positive realness of `I + 2rG^{−rI + rI}`. -/
theorem isPositiveReal_one_add_smul_of_ball_subset (S : LinearSystem 𝕜 m n m) {r : ℝ}
    (hr : 0 < r)
    (h : Metric.ball (-((r : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ))) r ⊆ S.stabilizingFeedback) :
    IsPositiveReal fun z ↦ 1 + (2 * (r : ℂ)) • S.complexify.transferFunction z := by
  obtain ⟨hK₀, hG⟩ := (S.ball_subset_stabilizingFeedback_iff_hInfNorm_le _ hr).mp h
  have hK₀a := (mem_stabilizingFeedback.mp hK₀).1
  have h0 : (0 : Matrix (Fin m) (Fin m) ℂ) ∈ admissibleFeedback S.complexify.D := by
    rw [mem_admissibleFeedback, Matrix.mul_zero, sub_zero, det_one]
    exact one_ne_zero
  have hℓ : (r : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) ∈
      admissibleFeedback (S.complexify.loopShift (-((r : ℂ) • 1))).D :=
    (mem_admissibleFeedback_inv_mul_iff hK₀a).mpr (by rwa [neg_add_cancel])
  have hT : (S.complexify.loopShift (-((r : ℂ) • 1))).loopShift ((r : ℂ) • 1) = S.complexify := by
    rw [S.complexify.loopShift_loopShift hK₀a hℓ, neg_add_cancel, S.complexify.loopShift_zero]
  have h3210 := (S.complexify.loopShift (-((r : ℂ) • 1))).hInfNorm_le_iff_isPositiveReal
    (Complex.ofReal_ne_zero.mpr hr.ne') hℓ
  rw [hT, Complex.norm_real, Real.norm_of_nonneg hr.le] at h3210
  exact h3210.mp hG

end LinearSystem

/-- The "if" direction of Lemma 3.2.19 for one ball: for a stabilizable and detectable system, if
`I + 2rG` is positive real, then `B_C(−rI, r) ⊆ S_C(G)`. Positive realness makes `I + rD`
invertible, so `−rI ∈ A_C(D)`; Lemma 3.2.10 gives `‖G^{−rI}‖_H∞ ≤ 1/r`; Lemma 3.2.2 makes `A_{−rI}`
Schur stable; and Lemma 3.2.7 applies. -/
theorem BoundedRealLemma.ball_subset_stabilizingFeedback_of_isPositiveReal_one_add_smul
    (hBRL : BoundedRealLemma) {S : LinearSystem 𝕜 m n m} (hS : S.Stabilizable)
    (hD : S.Detectable) {r : ℝ} (hr : 0 < r)
    (h : IsPositiveReal fun z ↦ 1 + (2 * (r : ℂ)) • S.complexify.transferFunction z) :
    Metric.ball (-((r : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ))) r ⊆ S.stabilizingFeedback := by
  -- `I + rD` is invertible, so `−rI ∈ A_C(D)`.
  have hU : IsUnit (1 + ((r : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) * S.complexify.D).det :=
    S.complexify.isUnit_det_one_add_mul_D_of_isPositiveReal
      (by simpa only [Matrix.smul_mul, Matrix.one_mul, smul_smul] using h)
  have hK₀ : -((r : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) ∈ admissibleFeedback S.complexify.D := by
    rw [mem_admissibleFeedback, Matrix.mul_neg, sub_neg_eq_add, Matrix.mul_smul, Matrix.mul_one]
    rw [Matrix.smul_mul, Matrix.one_mul] at hU
    exact hU.ne_zero
  have h0 : (0 : Matrix (Fin m) (Fin m) ℂ) ∈ admissibleFeedback S.complexify.D := by
    rw [mem_admissibleFeedback, Matrix.mul_zero, sub_zero, det_one]
    exact one_ne_zero
  have hℓ : (r : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) ∈
      admissibleFeedback (S.complexify.loopShift (-((r : ℂ) • 1))).D :=
    (mem_admissibleFeedback_inv_mul_iff hK₀).mpr (by rwa [neg_add_cancel])
  have hT : (S.complexify.loopShift (-((r : ℂ) • 1))).loopShift ((r : ℂ) • 1) = S.complexify := by
    rw [S.complexify.loopShift_loopShift hK₀ hℓ, neg_add_cancel, S.complexify.loopShift_zero]
  -- Lemma 3.2.10: `‖G^{−rI}‖_H∞ ≤ 1/r`.
  have h3210 := (S.complexify.loopShift (-((r : ℂ) • 1))).hInfNorm_le_iff_isPositiveReal
    (Complex.ofReal_ne_zero.mpr hr.ne') hℓ
  rw [hT, Complex.norm_real, Real.norm_of_nonneg hr.le] at h3210
  have hG := h3210.mpr h
  -- Lemma 3.2.2: `A_{−rI}` is Schur stable.
  have hGne : hInfNorm
      (S.complexify.loopShift (-((r : ℂ) • 1))).complexify.transferFunction ≠ ⊤ := by
    rw [LinearSystem.complexify_complex]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hG
  have hA := hBRL.schurStable_of_ne_top _
    ((S.complexify.stabilizable_loopShift_iff hK₀).mpr hS.complexify)
    ((S.complexify.detectable_loopShift_iff hK₀).mpr hD.complexify) hGne
  -- Lemma 3.2.7.
  exact (S.ball_subset_stabilizingFeedback_iff_hInfNorm_le _ hr).mpr
    ⟨LinearSystem.mem_stabilizingFeedback.mpr ⟨hK₀, hA⟩, hG⟩

/-! ### Lemma 3.2.19 -/

/-- Lemma 3.2.19: for a stabilizable and detectable square system,
`𝕄 := {K ∈ ℂ^{m×m} : K + K* negative definite} ⊆ S_C(G)` exactly when `G` is positive real. -/
theorem BoundedRealLemma.negDef_subset_stabilizingFeedback_iff (hBRL : BoundedRealLemma)
    {S : LinearSystem 𝕜 m n m} (hS : S.Stabilizable) (hD : S.Detectable) :
    {K : Matrix (Fin m) (Fin m) ℂ | (-(K + Kᴴ)).PosDef} ⊆ S.stabilizingFeedback ↔
      IsPositiveReal S.complexify.transferFunction := by
  rw [isPositiveReal_iff_forall_one_add_smul]
  constructor
  · intro h r hr
    exact S.isPositiveReal_one_add_smul_of_ball_subset hr
      ((ball_neg_smul_one_subset_negDef hr).trans h)
  · intro h K hK
    obtain ⟨r, hr, hKr⟩ := exists_mem_ball_neg_smul_one hK
    exact hBRL.ball_subset_stabilizingFeedback_of_isPositiveReal_one_add_smul hS hD hr (h r hr) hKr

end LureStability
