module

public import LureStability.SmallGain
public import Mathlib.Tactic.TFAE

/-!
# The complex structured stability radius: Definition 3.2.14 to Corollary 3.2.17

* Definition 3.2.14 (p. 39): `stabilityRadius A B C`, the complex structured stability radius
  `r_C(A; B, C) := inf{‖M‖ : M ∈ ℂ^{m×p}, σ(A + BMC) ⊄ 𝔻}`, in `[0, ∞]`.
* Proposition 3.2.15 (p. 40): `LinearSystem.stabilityRadius_eq_inv_hInfNorm`,
  `r_C(A; B, C) = ‖G‖_H∞⁻¹` for `(A, B, C, 0)` with `σ(A) ⊆ 𝔻`.
* Corollary 3.2.16 (p. 40), with the correction from Finding F5:
  `BoundedRealLemma.stabilityRadius_tfae`.
* Corollary 3.2.17 (p. 40), with the corrections from Finding F5:
  `LinearSystem.stabilityRadius_eq_iSup`, `r_C(A; B, C) = sup{r ≥ 0 : B_C(0, r) ⊆ S_C(G)}`.

For `(A, B, C, 0)`, every `M` is admissible and `A_M = A + BMC`
(`LinearSystem.mem_stabilizingFeedback_iff_of_D_eq_zero`). So `B_C(0, r) ⊆ S_C(G)` and
`r ≤ r_C(A; B, C)` both say that `A + BMC` is Schur stable whenever `‖M‖ < r`
(`LinearSystem.ball_zero_subset_stabilizingFeedback_iff_le_stabilityRadius`). Corollary 3.2.17
follows. The thesis cites Proposition 3.2.15 from Hinrichsen and Pritchard [27, Proposition 2.1].
Here it follows from this and Lemma 3.2.7 with `K = 0`, which gives `B_C(0, r) ⊆ S_C(G)` exactly
when `‖G‖_H∞ ≤ 1/r`. The proof of Lemma 3.2.7 contains the usual argument: if `‖G(z)‖ > 1/r` at
some `|z| > 1`, a rank-one `M` with `‖M‖ < r` puts `z` in `σ(A + BMC)`. In Corollary 3.2.16,
(a) ⇔ (c) is Corollary 3.2.6 and the above for the loop-shifted system, (a) ⇒ (b) is
Lemma 3.2.7, and (b) ⇒ (a) needs `A_K` Schur stable, which Lemma 3.2.2 gives.

Deviations from the thesis's statements:

* Definition 3.2.14 assumes `σ(A) ⊆ 𝔻`. Lean defines `r_C` for every `A`; when `A` is not Schur
  stable, `M = 0` gives `r_C = 0` (`stabilityRadius_eq_zero_of_not_schurStable`). The infimum
  is taken in `[0, ∞]`, so `r_C = ∞` when no `M` destabilizes.
* For `F = ℝ`, `r_C` is that of the complexified matrices, as `M` is complex anyway.
* Proposition 3.2.15 is stated over `F`, with `σ(A) ⊆ 𝔻` (Finding F5). Its `‖G‖_H∞⁻¹` is taken
  in `[0, ∞]`, so `G = 0` gives `r_C = ∞`.
* Corollary 3.2.16 assumes `(A, B, C, 0)` stabilizable and detectable (Finding F5), and `r > 0`.
  The bounded real lemma is a named hypothesis, for Lemma 3.2.2. `K` ranges over `ℂ^{m×p}`, which
  contains `F^{m×p}`.
* Corollary 3.2.17 centres the ball at `0` (Finding F5). With Lean's `r_C` it needs no
  assumption on `σ(A)`: both sides are `0` when `A` is not Schur stable.
-/

@[expose] public section

open Matrix
open scoped ENNReal Matrix.Norms.L2Operator NNReal

namespace LureStability

variable {𝕜 : Type*} [RCLike 𝕜] {m n p : ℕ}

/-- Definition 3.2.14: the complex structured stability radius
`r_C(A; B, C) := inf{‖M‖ : M ∈ ℂ^{m×p}, σ(A + BMC) ⊄ 𝔻}`, in `[0, ∞]`. -/
noncomputable def stabilityRadius (A : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin n) (Fin m) ℂ)
    (C : Matrix (Fin p) (Fin n) ℂ) : ℝ≥0∞ :=
  ⨅ (M : Matrix (Fin m) (Fin p) ℂ) (_ : ¬SchurStable (A + B * M * C)), ‖M‖ₑ

/-- If `A` is not Schur stable, then `M = 0` destabilizes, so `r_C(A; B, C) = 0`. -/
theorem stabilityRadius_eq_zero_of_not_schurStable {A : Matrix (Fin n) (Fin n) ℂ}
    (B : Matrix (Fin n) (Fin m) ℂ) (C : Matrix (Fin p) (Fin n) ℂ) (hA : ¬SchurStable A) :
    stabilityRadius A B C = 0 :=
  nonpos_iff_eq_zero.mp ((iInf₂_le (0 : Matrix (Fin m) (Fin p) ℂ)
    (by rwa [Matrix.mul_zero, Matrix.zero_mul, add_zero])).trans_eq eNorm_zero)

namespace LinearSystem

/-- For `(A, B, C, 0)`, every `M` is admissible and `A_M = A + BMC`, so `M ∈ S_C(G)` exactly when
`A + BMC` is Schur stable. -/
theorem mem_stabilizingFeedback_iff_of_D_eq_zero (S : LinearSystem 𝕜 m n p) (hD0 : S.D = 0)
    (M : Matrix (Fin m) (Fin p) ℂ) :
    M ∈ S.stabilizingFeedback ↔
      SchurStable (S.complexify.A + S.complexify.B * M * S.complexify.C) := by
  have hD : S.complexify.D = 0 := by
    change S.D.map (toComplex 𝕜) = 0
    rw [hD0]
    exact Matrix.map_zero _ (map_zero (toComplex 𝕜))
  have hM : M ∈ admissibleFeedback S.complexify.D := by
    rw [mem_admissibleFeedback, hD, Matrix.zero_mul, sub_zero, det_one]
    exact one_ne_zero
  rw [mem_stabilizingFeedback, and_iff_right hM, loopShift_A, hD, Matrix.zero_mul, sub_zero,
    inv_one, Matrix.mul_one]

/-- For `(A, B, C, 0)`, `B_C(0, r) ⊆ S_C(G)` exactly when `r ≤ r_C(A; B, C)`: both say that
`A + BMC` is Schur stable whenever `‖M‖ < r`. -/
theorem ball_zero_subset_stabilizingFeedback_iff_le_stabilityRadius (S : LinearSystem 𝕜 m n p)
    (hD0 : S.D = 0) (r : ℝ) :
    Metric.ball 0 r ⊆ S.stabilizingFeedback ↔
      ENNReal.ofReal r ≤ stabilityRadius S.complexify.A S.complexify.B S.complexify.C := by
  simp only [stabilityRadius, le_iInf_iff, ← ofReal_norm]
  refine ⟨fun h M hM ↦ ENNReal.ofReal_le_ofReal (not_lt.mp fun hlt ↦ hM ?_), fun h M hM ↦ ?_⟩
  · exact (S.mem_stabilizingFeedback_iff_of_D_eq_zero hD0 M).mp (h (mem_ball_zero_iff.mpr hlt))
  · refine (S.mem_stabilizingFeedback_iff_of_D_eq_zero hD0 M).mpr (not_not.mp fun hns ↦ ?_)
    have h1 := h M hns
    rw [ENNReal.ofReal_le_ofReal_iff (norm_nonneg M)] at h1
    exact absurd (mem_ball_zero_iff.mp hM) (not_lt.mpr h1)

/-- Corollary 3.2.17, with the corrections from Finding F5: for `(A, B, C, 0)`,
`r_C(A; B, C) = sup{r ≥ 0 : B_C(0, r) ⊆ S_C(G)}`. -/
theorem stabilityRadius_eq_iSup (S : LinearSystem 𝕜 m n p) (hD0 : S.D = 0) :
    stabilityRadius S.complexify.A S.complexify.B S.complexify.C =
      ⨆ (r : ℝ≥0) (_ : Metric.ball (0 : Matrix (Fin m) (Fin p) ℂ) r ⊆ S.stabilizingFeedback),
        (r : ℝ≥0∞) := by
  refine le_antisymm (ENNReal.le_of_forall_nnreal_lt fun r hr ↦ le_iSup₂_of_le r ?_ le_rfl)
    (iSup₂_le fun r hr ↦ ?_)
  · rw [S.ball_zero_subset_stabilizingFeedback_iff_le_stabilityRadius hD0,
      ENNReal.ofReal_coe_nnreal]
    exact hr.le
  · have h := (S.ball_zero_subset_stabilizingFeedback_iff_le_stabilityRadius hD0 r).mp hr
    rwa [ENNReal.ofReal_coe_nnreal] at h

/-- Proposition 3.2.15 (Hinrichsen and Pritchard [27, Proposition 2.1]): for `(A, B, C, 0)` with
`σ(A) ⊆ 𝔻`, `r_C(A; B, C) = ‖G‖_H∞⁻¹`. -/
theorem stabilityRadius_eq_inv_hInfNorm (S : LinearSystem 𝕜 m n p) (hD0 : S.D = 0)
    (hA : SchurStable S.A) :
    stabilityRadius S.complexify.A S.complexify.B S.complexify.C =
      (hInfNorm S.complexify.transferFunction)⁻¹ := by
  have h0 : (0 : Matrix (Fin m) (Fin p) ℂ) ∈ S.stabilizingFeedback := by
    rw [S.mem_stabilizingFeedback_iff_of_D_eq_zero hD0, Matrix.mul_zero, Matrix.zero_mul,
      add_zero]
    exact schurStable_map_toComplex.mpr hA
  -- For `r > 0`: `r ≤ r_C` exactly when `B_C(0, r) ⊆ S_C(G)`, exactly when `‖G‖_H∞ ≤ 1/r` by
  -- Lemma 3.2.7 with `K = 0`.
  have key (r : ℝ≥0) (hr : 0 < r) :
      (r : ℝ≥0∞) ≤ stabilityRadius S.complexify.A S.complexify.B S.complexify.C ↔
        (r : ℝ≥0∞) ≤ (hInfNorm S.complexify.transferFunction)⁻¹ := by
    have hr' : (0 : ℝ) < r := hr
    have h1 := S.ball_zero_subset_stabilizingFeedback_iff_le_stabilityRadius hD0 r
    have h2 := S.ball_subset_stabilizingFeedback_iff_hInfNorm_le 0 hr'
    rw [ENNReal.ofReal_coe_nnreal] at h1
    rw [S.complexify.loopShift_zero, and_iff_right h0, one_div, ENNReal.ofReal_inv_of_pos hr',
      ENNReal.ofReal_coe_nnreal] at h2
    rw [← h1, h2, ENNReal.le_inv_iff_le_inv]
  refine le_antisymm (ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_)
    (ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_)
  · rcases eq_zero_or_pos r with rfl | hr0
    · simp
    · exact (key r hr0).mp hr.le
  · rcases eq_zero_or_pos r with rfl | hr0
    · simp
    · exact (key r hr0).mpr hr.le

end LinearSystem

/-- Corollary 3.2.16, with the correction from Finding F5: let `(A, B, C, 0)` be stabilizable and
detectable, `K ∈ ℂ^{m×p}` and `r > 0`. The following are equivalent:
(a) `B_C(K, r) ⊆ S_C(G)`; (b) `‖G^K‖_H∞ ≤ 1/r`; (c) `r_C(A_K; B_K, C_K) ≥ r`. -/
theorem BoundedRealLemma.stabilityRadius_tfae (hBRL : BoundedRealLemma)
    {S : LinearSystem 𝕜 m n p} (hS : S.Stabilizable) (hD : S.Detectable) (hD0 : S.D = 0)
    (K : Matrix (Fin m) (Fin p) ℂ) {r : ℝ} (hr : 0 < r) :
    List.TFAE [Metric.ball K r ⊆ S.stabilizingFeedback,
      hInfNorm (S.complexify.loopShift K).transferFunction ≤ ENNReal.ofReal (1 / r),
      ENNReal.ofReal r ≤ stabilityRadius (S.complexify.loopShift K).A
        (S.complexify.loopShift K).B (S.complexify.loopShift K).C] := by
  have hDc : S.complexify.D = 0 := by
    change S.D.map (toComplex 𝕜) = 0
    rw [hD0]
    exact Matrix.map_zero _ (map_zero (toComplex 𝕜))
  have hK : K ∈ admissibleFeedback S.complexify.D := by
    rw [mem_admissibleFeedback, hDc, Matrix.zero_mul, sub_zero, det_one]
    exact one_ne_zero
  have hDK : (S.complexify.loopShift K).D = 0 := by
    rw [LinearSystem.loopShift_D, hDc, Matrix.mul_zero]
  -- (a) ⇔ (c): Corollary 3.2.6, then the stability radius of the loop-shifted system.
  tfae_have 1 ↔ 3 := by
    rw [S.ball_subset_stabilizingFeedback_iff hK r,
      (S.complexify.loopShift K).ball_zero_subset_stabilizingFeedback_iff_le_stabilityRadius
        hDK r,
      LinearSystem.complexify_complex]
  -- (a) ⇒ (b): Lemma 3.2.7.
  tfae_have 1 → 2 := fun h ↦ ((S.ball_subset_stabilizingFeedback_iff_hInfNorm_le K hr).mp h).2
  -- (b) ⇒ (a): Lemma 3.2.2 makes `A_K` Schur stable, and Lemma 3.2.7 applies.
  tfae_have 2 → 1 := fun h ↦ by
    have hG : hInfNorm (S.complexify.loopShift K).complexify.transferFunction ≠ ⊤ := by
      rw [LinearSystem.complexify_complex]
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
    have hA := hBRL.schurStable_of_ne_top _
      ((S.complexify.stabilizable_loopShift_iff hK).mpr hS.complexify)
      ((S.complexify.detectable_loopShift_iff hK).mpr hD.complexify) hG
    exact (S.ball_subset_stabilizingFeedback_iff_hInfNorm_le K hr).mpr
      ⟨LinearSystem.mem_stabilizingFeedback.mpr ⟨hK, hA⟩, h⟩
  tfae_finish

end LureStability
