module

public import LureStability.FeedbackDeterminant

/-!
# The ball condition

Lemma 3.2.5, Corollary 3.2.6 and Lemma 3.2.7, with `S_C(G)` in state-space form
(`LinearSystem.stabilizingFeedback`) and `B_C(K, r)` the open ball `Metric.ball K r` of complex
matrices.

* `LinearSystem.loopShift_loopShift`: shifting by `K` and then by `M` is shifting by `K + M`. This
  is the state-space form of the second part of Lemma 3.1.5. Its proof compares the two systems'
  equations through Lemma 3.1.4 (a) (`LinearSystem.ext_of_step`).
* Lemma 3.2.5 is `LinearSystem.mem_stabilizingFeedback_loopShift_iff`: for `K ∈ A_C(D)`,
  `M ∈ S_C(G^K)` exactly when `K + M ∈ S_C(G)`. That is `S_C(G) + {−K} = S_C(G^K)`.
* Corollary 3.2.6 is `LinearSystem.ball_subset_stabilizingFeedback_iff`.
* Lemma 3.2.7 is `LinearSystem.ball_subset_stabilizingFeedback_iff_hInfNorm_le`:
  `B_C(K, r) ⊆ S_C(G)` exactly when `K ∈ S_C(G)` and `‖G^K‖_H∞ ≤ 1/r`, where `G^K` is the transfer
  function of the loop-shifted complexified system (`G^K(z)` by Lemma 3.1.4 (b)). The condition
  `K ∈ S_C(G)` makes `A_K` Schur stable, so that `G^K` is defined on all of `|z| ≥ 1`; the thesis's
  `‖G^K‖_H∞ ≤ 1/r` contains it for stabilizable and detectable systems, by Lemma 3.2.2.

The proof of Lemma 3.2.7 locates eigenvalues with the determinant identity of Stage 4.2 where the
thesis argues with rational functions. It needs two analytic facts about the transfer function:
`G(z) → D` as `|z| → ∞` (`LinearSystem.norm_D_le`), and a bound on `|z| > 1` extends to `|z| = 1`
(`LinearSystem.norm_transferFunction_le_of_one_le`). The second holds because `G` is continuous
wherever `zI − A` is invertible, and elsewhere Lean's `G(z)` is `D`.
-/

@[expose] public section

open Filter Matrix Topology
open scoped Matrix.Norms.L2Operator

namespace LureStability

variable {𝕜 : Type*} [RCLike 𝕜] {m n p : ℕ}

/-- For a complex matrix, `z ∈ σ(A)` exactly when `zI − A` is singular. -/
theorem mem_spectrum_iff_det {A : Matrix (Fin n) (Fin n) ℂ} {z : ℂ} :
    z ∈ spectrum ℂ A ↔ (z • 1 - A).det = 0 := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not]

/-- A complex matrix is Schur stable exactly when `zI − A` is invertible for every `|z| ≥ 1`. -/
theorem schurStable_iff_det {A : Matrix (Fin n) (Fin n) ℂ} :
    SchurStable A ↔ ∀ z : ℂ, 1 ≤ ‖z‖ → (z • 1 - A).det ≠ 0 := by
  have hmap : A.map (toComplex ℂ) = A := by simp [toComplex_complex]
  rw [schurStable_iff, hmap]
  refine ⟨fun h z hz hdet ↦ (not_lt.mpr hz) (h z (mem_spectrum_iff_det.mpr hdet)),
    fun h z hz ↦ ?_⟩
  by_contra hlt
  exact h z (not_lt.mp hlt) (mem_spectrum_iff_det.mp hz)

/-- `z ↦ (zI − A)⁻¹` is continuous wherever `zI − A` is invertible. -/
theorem continuousAt_inv_smul_sub {A : Matrix (Fin n) (Fin n) ℂ} {z₀ : ℂ}
    (hz₀ : IsUnit (z₀ • 1 - A).det) : ContinuousAt (fun z : ℂ ↦ (z • 1 - A)⁻¹) z₀ := by
  have hu : IsUnit (z₀ • 1 - A) := (isUnit_iff_isUnit_det _).mpr hz₀
  have h1 := NormedRing.inverse_continuousAt hu.unit
  rw [hu.unit_spec] at h1
  have h2 : Continuous fun z : ℂ ↦ z • (1 : Matrix (Fin n) (Fin n) ℂ) - A :=
    (continuous_id.smul continuous_const).sub continuous_const
  simp only [nonsing_inv_eq_ringInverse]
  exact ContinuousAt.comp (x := z₀)
    (f := fun z : ℂ ↦ z • (1 : Matrix (Fin n) (Fin n) ℂ) - A) h1 h2.continuousAt

/-- `(zI − A)⁻¹ → 0` as `|z| → ∞`. -/
theorem tendsto_inv_smul_sub_cobounded (A : Matrix (Fin n) (Fin n) ℂ) :
    Tendsto (fun z : ℂ ↦ (z • 1 - A)⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := by
  refine (spectrum.resolvent_tendsto_cobounded (𝕜 := ℂ) A).congr fun z ↦ ?_
  rw [resolvent, Algebra.algebraMap_eq_smul_one, nonsing_inv_eq_ringInverse]

/-- If `‖X‖ ≤ 1/r` and `‖M‖ < r`, then `I − XM` is invertible, by Lemma 3.2.4 (a). -/
theorem det_one_sub_mul_ne_zero {X : Matrix (Fin p) (Fin m) ℂ} {M : Matrix (Fin m) (Fin p) ℂ}
    {r : ℝ} (hr : 0 < r) (hX : ‖X‖ ≤ 1 / r) (hM : ‖M‖ < r) : (1 - X * M).det ≠ 0 := by
  intro h
  rcases (norm_nonneg M).eq_or_lt with hM0 | hM0
  · rw [norm_eq_zero.mp hM0.symm, Matrix.mul_zero, sub_zero, det_one] at h
    exact one_ne_zero h
  · have h1 : 1 / ‖M‖ ≤ 1 / r := (one_div_norm_le_of_det_eq_zero h).trans hX
    rw [one_div_le_one_div hM0 hr] at h1
    linarith

namespace LinearSystem

/-- Two systems are equal if every solution of the equations of the first solves those of the
second. -/
theorem ext_of_step {S T : LinearSystem 𝕜 m n p}
    (h : ∀ ξ ξ' w η, (ξ' = toEuclideanLin S.A ξ + toEuclideanLin S.B w ∧
        η = toEuclideanLin S.C ξ + toEuclideanLin S.D w) →
      (ξ' = toEuclideanLin T.A ξ + toEuclideanLin T.B w ∧
        η = toEuclideanLin T.C ξ + toEuclideanLin T.D w)) : S = T := by
  have hA : S.A = T.A := toEuclideanLin.injective <| LinearMap.ext fun ξ ↦ by
    simpa using (h ξ _ 0 _ ⟨rfl, rfl⟩).1
  have hB : S.B = T.B := toEuclideanLin.injective <| LinearMap.ext fun w ↦ by
    simpa using (h 0 _ w _ ⟨rfl, rfl⟩).1
  have hC : S.C = T.C := toEuclideanLin.injective <| LinearMap.ext fun ξ ↦ by
    simpa using (h ξ _ 0 _ ⟨rfl, rfl⟩).2
  have hD : S.D = T.D := toEuclideanLin.injective <| LinearMap.ext fun w ↦ by
    simpa using (h 0 _ w _ ⟨rfl, rfl⟩).2
  cases S
  cases T
  simp only [LinearSystem.mk.injEq]
  exact ⟨hA, hB, hC, hD⟩

/-- Consecutive loop shifts: for `K ∈ A_C(D)` and `M ∈ A_C(D^K)`, shifting by `K` and then by `M`
is shifting by `K + M`. -/
theorem loopShift_loopShift (S : LinearSystem 𝕜 m n p) {K M : Matrix (Fin m) (Fin p) 𝕜}
    (hK : K ∈ admissibleFeedback S.D) (hM : M ∈ admissibleFeedback (S.loopShift K).D) :
    (S.loopShift K).loopShift M = S.loopShift (K + M) := by
  have hKM : K + M ∈ admissibleFeedback S.D := (mem_admissibleFeedback_inv_mul_iff hK).mp hM
  refine ext_of_step fun ξ ξ' w η h ↦ ?_
  have h1 := (step_iff_loopShift (S.loopShift K) hM ξ ξ' (w + toEuclideanLin M η) η).mpr
  rw [add_sub_cancel_right] at h1
  have h2 := (step_iff_loopShift S hK ξ ξ'
    (w + toEuclideanLin M η + toEuclideanLin K η) η).mpr
  rw [add_sub_cancel_right] at h2
  have h3 := (step_iff_loopShift S hKM ξ ξ'
    (w + toEuclideanLin M η + toEuclideanLin K η) η).mp (h2 (h1 h))
  have hw : w + toEuclideanLin M η + toEuclideanLin K η - toEuclideanLin (K + M) η = w := by
    rw [map_add, LinearMap.add_apply]
    abel
  rwa [hw] at h3

/-- Lemma 3.2.5: for `K ∈ A_C(D)`, `M ∈ S_C(G^K)` exactly when `K + M ∈ S_C(G)`, so
`S_C(G) + {−K} = S_C(G^K)`. -/
theorem mem_stabilizingFeedback_loopShift_iff (S : LinearSystem 𝕜 m n p)
    {K M : Matrix (Fin m) (Fin p) ℂ} (hK : K ∈ admissibleFeedback S.complexify.D) :
    M ∈ (S.complexify.loopShift K).stabilizingFeedback ↔ K + M ∈ S.stabilizingFeedback := by
  simp only [mem_stabilizingFeedback, complexify_complex]
  have hiff := mem_admissibleFeedback_inv_mul_iff (M := M) hK
  constructor
  · rintro ⟨hM, hstab⟩
    exact ⟨hiff.mp hM, by rwa [← S.complexify.loopShift_loopShift hK hM]⟩
  · rintro ⟨hKM, hstab⟩
    have hM := hiff.mpr hKM
    exact ⟨hM, by rwa [S.complexify.loopShift_loopShift hK hM]⟩

/-- Corollary 3.2.6: for `K ∈ A_C(D)`, `B_C(K, r) ⊆ S_C(G)` exactly when
`B_C(0, r) ⊆ S_C(G^K)`. -/
theorem ball_subset_stabilizingFeedback_iff (S : LinearSystem 𝕜 m n p)
    {K : Matrix (Fin m) (Fin p) ℂ} (hK : K ∈ admissibleFeedback S.complexify.D) (r : ℝ) :
    Metric.ball K r ⊆ S.stabilizingFeedback ↔
      Metric.ball 0 r ⊆ (S.complexify.loopShift K).stabilizingFeedback := by
  constructor
  · intro h M hM
    rw [S.mem_stabilizingFeedback_loopShift_iff hK]
    apply h
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact mem_ball_zero_iff.mp hM
  · intro h M hM
    have hMK : M - K ∈ Metric.ball (0 : Matrix (Fin m) (Fin p) ℂ) r := by
      rw [mem_ball_zero_iff, ← dist_eq_norm]
      exact hM
    have := h hMK
    rwa [S.mem_stabilizingFeedback_loopShift_iff hK, add_sub_cancel] at this

variable (T : LinearSystem ℂ m n p)

/-- The transfer function is continuous wherever `zI − A` is invertible. -/
theorem continuousAt_transferFunction {z₀ : ℂ} (hz₀ : IsUnit (z₀ • 1 - T.A).det) :
    ContinuousAt T.transferFunction z₀ := by
  have hmul : Continuous fun X : Matrix (Fin n) (Fin n) ℂ ↦ T.C * X * T.B + T.D :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).add
      continuous_const
  exact hmul.continuousAt.comp (continuousAt_inv_smul_sub hz₀)

/-- `G(z) → D` as `|z| → ∞`. -/
theorem tendsto_transferFunction_cobounded :
    Tendsto T.transferFunction (Bornology.cobounded ℂ) (𝓝 T.D) := by
  have hmul : Continuous fun X : Matrix (Fin n) (Fin n) ℂ ↦ T.C * X * T.B + T.D :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).add
      continuous_const
  have h := (hmul.tendsto 0).comp (tendsto_inv_smul_sub_cobounded T.A)
  rw [Matrix.mul_zero, Matrix.zero_mul, zero_add] at h
  exact h

/-- If `‖G(z)‖ ≤ c` for all `|z| > 1`, then `‖D‖ ≤ c`. -/
theorem norm_D_le {c : ℝ} (h : ∀ z : ℂ, 1 < ‖z‖ → ‖T.transferFunction z‖ ≤ c) : ‖T.D‖ ≤ c := by
  refine le_of_tendsto T.tendsto_transferFunction_cobounded.norm ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 1] with z hz
  exact h z hz

/-- A bound `‖G(z)‖ ≤ c` on `|z| > 1` extends to `|z| ≥ 1`. Where `zI − A` is invertible, `G` is
continuous; where it is not, Lean's `G(z)` is `D`, and `‖D‖ ≤ c` by `norm_D_le`. -/
theorem norm_transferFunction_le_of_one_le {c : ℝ}
    (h : ∀ z : ℂ, 1 < ‖z‖ → ‖T.transferFunction z‖ ≤ c) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖T.transferFunction z‖ ≤ c := by
  rcases hz.lt_or_eq with hz' | hz'
  · exact h z hz'
  by_cases hdet : ¬IsUnit (z • 1 - T.A).det
  · rw [transferFunction, nonsing_inv_apply_not_isUnit _ hdet, Matrix.mul_zero, Matrix.zero_mul,
      zero_add]
    exact T.norm_D_le h
  rw [not_not] at hdet
  -- On `|z| = 1`, approach `z` along `(1 + 1/(k + 1))z`.
  have hcont := (T.continuousAt_transferFunction hdet).norm
  have hseq : Tendsto (fun k : ℕ ↦ ((1 + 1 / ((k : ℝ) + 1) : ℝ) : ℂ) * z) atTop (𝓝 z) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 + 1 / ((k : ℝ) + 1) : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)
    have h2 := ((Complex.continuous_ofReal.tendsto 1).comp h1).mul_const z
    simpa using h2
  refine le_of_tendsto (hcont.tendsto.comp hseq) (Eventually.of_forall fun k ↦ h _ ?_)
  have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  change 1 < ‖((1 + 1 / ((k : ℝ) + 1) : ℝ) : ℂ) * z‖
  rw [norm_mul, Complex.norm_real, ← hz', mul_one,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + 1 / ((k : ℝ) + 1))]
  linarith

/-- Lemma 3.2.7 for `K = 0` and a complex system: `B_C(0, r) ⊆ S_C(G)` exactly when `A` is Schur
stable and `‖G(z)‖ ≤ 1/r` for all `|z| > 1`. -/
theorem ball_zero_subset_stabilizingFeedback_iff {r : ℝ} (hr : 0 < r) :
    Metric.ball 0 r ⊆ T.stabilizingFeedback ↔
      SchurStable T.A ∧ ∀ z : ℂ, 1 < ‖z‖ → ‖T.transferFunction z‖ ≤ 1 / r := by
  constructor
  · intro h
    have h0 := mem_stabilizingFeedback.mp (h (Metric.mem_ball_self hr))
    have hA : SchurStable T.A := by simpa [complexify_complex] using h0.2
    refine ⟨hA, fun z hz ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hr' : 0 < 1 / r := one_div_pos.mpr hr
    have hG0 : T.transferFunction z ≠ 0 := fun h0' ↦ by
      rw [h0', norm_zero] at hlt
      linarith
    -- Lemma 3.2.4 (b) gives `M` with `‖M‖ = 1/‖G(z)‖ < r` and `det(I − G(z)M) = 0`.
    obtain ⟨M, hMnorm, hMdet⟩ := exists_norm_eq_one_div_and_det_eq_zero hG0
    have hMpos : 0 < ‖M‖ := by
      rcases (norm_nonneg M).eq_or_lt with h0' | h0'
      · rw [← h0', div_zero] at hMnorm
        rw [hMnorm] at hlt
        linarith
      · exact h0'
    have hMr : ‖M‖ < r := by
      rw [hMnorm] at hlt
      exact (one_div_lt_one_div hr hMpos).mp hlt
    have hMS := mem_stabilizingFeedback.mp (h (mem_ball_zero_iff.mpr hMr))
    rw [complexify_complex] at hMS
    obtain ⟨hMadm, hMstab⟩ := hMS
    -- Then `z` is an eigenvalue of `A_M`, by the determinant identity.
    have hid := T.det_smul_sub_loopShift_mul_det hMadm
      (isUnit_iff_ne_zero.mpr (schurStable_iff_det.mp hA z hz.le))
    rw [hMdet, mul_zero] at hid
    exact schurStable_iff_det.mp hMstab z hz.le
      ((mul_eq_zero.mp hid).resolve_right (mem_admissibleFeedback.mp hMadm))
  · rintro ⟨hA, hG⟩ M hM
    have hMr : ‖M‖ < r := mem_ball_zero_iff.mp hM
    rw [mem_stabilizingFeedback, complexify_complex]
    have hadm : M ∈ admissibleFeedback T.D :=
      mem_admissibleFeedback.mpr (det_one_sub_mul_ne_zero hr (T.norm_D_le hG) hMr)
    refine ⟨hadm, schurStable_iff_det.mpr fun z hz h0 ↦ ?_⟩
    have hz' : (z • 1 - T.A).det ≠ 0 := schurStable_iff_det.mp hA z hz
    have hGM : (1 - T.transferFunction z * M).det ≠ 0 :=
      det_one_sub_mul_ne_zero hr (T.norm_transferFunction_le_of_one_le hG hz) hMr
    have hid := T.det_smul_sub_loopShift_mul_det hadm (isUnit_iff_ne_zero.mpr hz')
    rw [h0, zero_mul] at hid
    exact mul_ne_zero hz' hGM hid.symm

/-- Lemma 3.2.7: `B_C(K, r) ⊆ S_C(G)` exactly when `K ∈ S_C(G)` and `‖G^K‖_H∞ ≤ 1/r`, where `G^K`
is the transfer function of the loop-shifted complexified system. -/
theorem ball_subset_stabilizingFeedback_iff_hInfNorm_le (S : LinearSystem 𝕜 m n p)
    (K : Matrix (Fin m) (Fin p) ℂ) {r : ℝ} (hr : 0 < r) :
    Metric.ball K r ⊆ S.stabilizingFeedback ↔
      K ∈ S.stabilizingFeedback ∧
        hInfNorm (S.complexify.loopShift K).transferFunction ≤ ENNReal.ofReal (1 / r) := by
  rw [hInfNorm_le_ofReal_iff (one_div_pos.mpr hr).le]
  constructor
  · intro h
    have hK := h (Metric.mem_ball_self hr)
    have h0 := (S.ball_subset_stabilizingFeedback_iff (mem_stabilizingFeedback.mp hK).1 r).mp h
    exact ⟨hK, (((S.complexify.loopShift K).ball_zero_subset_stabilizingFeedback_iff hr).mp
      h0).2⟩
  · rintro ⟨hK, hG⟩
    obtain ⟨hKadm, hKstab⟩ := mem_stabilizingFeedback.mp hK
    exact (S.ball_subset_stabilizingFeedback_iff hKadm r).mpr
      (((S.complexify.loopShift K).ball_zero_subset_stabilizingFeedback_iff hr).mpr
        ⟨hKstab, hG⟩)

end LinearSystem

end LureStability
