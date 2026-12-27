module

public import LureStability.TransferFunction

/-!
# Lemma 3.2.4 and the feedback determinant identity

* Lemma 3.2.4 (a) is `one_div_norm_le_of_det_eq_zero`: if `det(I − DM) = 0` then
  `‖D‖ ≥ 1/‖M‖`. It does not need `D ≠ 0`.
* Lemma 3.2.4 (b) is `exists_norm_eq_one_div_and_det_eq_zero`: for `D ≠ 0` some `M` has
  `‖D‖ = 1/‖M‖` and `det(I − DM) = 0`. The thesis takes `M := ‖D‖⁻² ξξ*D*` for a unit vector `ξ`
  with `‖Dξ‖ = ‖D‖`. The formal proof takes `M := ‖D‖⁻² D*` for the same `ξ`: then
  `‖M‖ = 1/‖D‖` because `‖D*‖ = ‖D‖`, and `(I − DM)Dξ = 0` because `D*Dξ = ‖D‖²ξ`
  (`conjTranspose_mul_self_apply_eq`).
* `LinearSystem.det_smul_sub_loopShift_mul_det` is the identity
  `det(zI − A_M) · det(I − DM) = det(zI − A) · det(I − G(z)M)` for admissible `M` and `z` with
  `zI − A` invertible. It comes from `zI − A_M = (zI − A)(I − (zI − A)⁻¹BM(I − DM)⁻¹C)` and two
  applications of Sylvester's determinant theorem.
-/

@[expose] public section

open Matrix RCLike
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace LureStability

variable {𝕜 : Type*} [RCLike 𝕜] {m n p : ℕ}

/-- If `det(I − DM) = 0`, some `ξ ≠ 0` has `D(Mξ) = ξ`. -/
theorem exists_ne_zero_apply_eq_of_det_eq_zero {D : Matrix (Fin p) (Fin m) 𝕜}
    {M : Matrix (Fin m) (Fin p) 𝕜} (h : (1 - D * M).det = 0) :
    ∃ ξ : EuclideanSpace 𝕜 (Fin p), ξ ≠ 0 ∧ toEuclideanLin D (toEuclideanLin M ξ) = ξ := by
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.mpr h
  rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, sub_eq_zero] at hv
  exact ⟨WithLp.toLp 2 v, fun h0 ↦ hv0 (congrArg WithLp.ofLp h0), by
    rw [toLpLin_toLp, toLin'_apply, toLpLin_toLp, toLin'_apply, ← hv]⟩

/-- Lemma 3.2.4 (a): if `det(I − DM) = 0`, then `‖D‖ ≥ 1/‖M‖`. -/
theorem one_div_norm_le_of_det_eq_zero {D : Matrix (Fin p) (Fin m) 𝕜}
    {M : Matrix (Fin m) (Fin p) 𝕜} (h : (1 - D * M).det = 0) : 1 / ‖M‖ ≤ ‖D‖ := by
  obtain ⟨ξ, hξ0, hξ⟩ := exists_ne_zero_apply_eq_of_det_eq_zero h
  have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
  have hle : 1 * ‖ξ‖ ≤ ‖D‖ * ‖M‖ * ‖ξ‖ := by
    calc 1 * ‖ξ‖ = ‖toEuclideanLin D (toEuclideanLin M ξ)‖ := by rw [hξ, one_mul]
      _ ≤ ‖D‖ * ‖toEuclideanLin M ξ‖ := norm_toEuclideanLin_apply_le _ _
      _ ≤ ‖D‖ * (‖M‖ * ‖ξ‖) :=
          mul_le_mul_of_nonneg_left (norm_toEuclideanLin_apply_le _ _) (norm_nonneg _)
      _ = ‖D‖ * ‖M‖ * ‖ξ‖ := by ring
  have h1 : 1 ≤ ‖D‖ * ‖M‖ := le_of_mul_le_mul_right hle hpos
  rcases (norm_nonneg M).eq_or_lt with hM | hM
  · rw [← hM, div_zero]
    exact norm_nonneg D
  · rw [div_le_iff₀ hM]
    exact h1

/-- A matrix attains its norm on the unit sphere. -/
theorem exists_norm_eq_one_norm_apply_eq {D : Matrix (Fin p) (Fin m) 𝕜} (hD : D ≠ 0) :
    ∃ ξ : EuclideanSpace 𝕜 (Fin m), ‖ξ‖ = 1 ∧ ‖toEuclideanLin D ξ‖ = ‖D‖ := by
  have hcont : Continuous fun ξ : EuclideanSpace 𝕜 (Fin m) ↦ ‖toEuclideanLin D ξ‖ :=
    (toEuclideanLin.trans LinearMap.toContinuousLinearMap D).continuous.norm
  obtain ⟨ξ, hξB, hmax⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace 𝕜 (Fin m)) 1).exists_isMaxOn
      (Metric.nonempty_closedBall.mpr zero_le_one) hcont.continuousOn
  have hξ1 : ‖ξ‖ ≤ 1 := mem_closedBall_zero_iff.mp hξB
  have hDpos : 0 < ‖D‖ := norm_pos_iff.mpr hD
  -- The maximum of `‖Dx‖` over the unit ball bounds `‖D‖`.
  have hle : ‖D‖ ≤ ‖toEuclideanLin D ξ‖ := by
    refine (l2_opNorm_le_iff D (norm_nonneg _)).mpr fun x ↦ ?_
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hy : ‖((‖x‖⁻¹ : ℝ) : 𝕜) • x‖ = 1 := by
      rw [norm_smul, norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hxpos.le),
        inv_mul_cancel₀ hxpos.ne']
    have h := isMaxOn_iff.mp hmax _ (mem_closedBall_zero_iff.mpr hy.le)
    rw [map_smul, norm_smul, norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hxpos.le)] at h
    calc ‖toEuclideanLin D x‖ ≤ ‖x‖ * ‖toEuclideanLin D ξ‖ := (inv_mul_le_iff₀ hxpos).mp h
      _ = ‖toEuclideanLin D ξ‖ * ‖x‖ := mul_comm _ _
  have hge : ‖toEuclideanLin D ξ‖ ≤ ‖D‖ * ‖ξ‖ := norm_toEuclideanLin_apply_le _ _
  refine ⟨ξ, le_antisymm hξ1 ?_,
    le_antisymm (hge.trans (mul_le_of_le_one_right hDpos.le hξ1)) hle⟩
  nlinarith

/-- If `‖ξ‖ = 1` and `‖Dξ‖ = ‖D‖`, then `D*Dξ = ‖D‖²ξ`. -/
theorem conjTranspose_mul_self_apply_eq {D : Matrix (Fin p) (Fin m) 𝕜}
    {ξ : EuclideanSpace 𝕜 (Fin m)} (hξ1 : ‖ξ‖ = 1) (hDξ : ‖toEuclideanLin D ξ‖ = ‖D‖) :
    toEuclideanLin (Dᴴ * D) ξ = ((‖D‖ ^ 2 : ℝ) : 𝕜) • ξ := by
  have hinner : ⟪toEuclideanLin (Dᴴ * D) ξ, ξ⟫_𝕜 = ((‖D‖ ^ 2 : ℝ) : 𝕜) := by
    rw [toLpLin_mul_same, LinearMap.comp_apply, toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K, hDξ]
    push_cast
    rfl
  have hnorm : ‖toEuclideanLin (Dᴴ * D) ξ‖ ≤ ‖D‖ ^ 2 := by
    calc ‖toEuclideanLin (Dᴴ * D) ξ‖ ≤ ‖Dᴴ * D‖ * ‖ξ‖ := norm_toEuclideanLin_apply_le _ _
      _ = ‖D‖ ^ 2 := by rw [l2_opNorm_conjTranspose_mul_self, hξ1, mul_one, sq]
  -- `‖D*Dξ − ‖D‖²ξ‖² = ‖D*Dξ‖² − ‖D‖⁴ ≤ 0`.
  have key : ‖toEuclideanLin (Dᴴ * D) ξ - ((‖D‖ ^ 2 : ℝ) : 𝕜) • ξ‖ ^ 2 =
      ‖toEuclideanLin (Dᴴ * D) ξ‖ ^ 2 - (‖D‖ ^ 2) ^ 2 := by
    rw [norm_sub_sq (𝕜 := 𝕜), inner_smul_right, hinner, ← ofReal_mul, ofReal_re, norm_smul,
      norm_ofReal, abs_of_nonneg (sq_nonneg ‖D‖), hξ1]
    ring
  have hle : ‖toEuclideanLin (Dᴴ * D) ξ - ((‖D‖ ^ 2 : ℝ) : 𝕜) • ξ‖ ^ 2 ≤ 0 := by
    rw [key]
    nlinarith [norm_nonneg (toEuclideanLin (Dᴴ * D) ξ)]
  have h0 : ‖toEuclideanLin (Dᴴ * D) ξ - ((‖D‖ ^ 2 : ℝ) : 𝕜) • ξ‖ = 0 :=
    pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hle (sq_nonneg _))
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- Lemma 3.2.4 (b): for `D ≠ 0` some `M` has `‖D‖ = 1/‖M‖` and `det(I − DM) = 0`. -/
theorem exists_norm_eq_one_div_and_det_eq_zero {D : Matrix (Fin p) (Fin m) 𝕜} (hD : D ≠ 0) :
    ∃ M : Matrix (Fin m) (Fin p) 𝕜, ‖D‖ = 1 / ‖M‖ ∧ (1 - D * M).det = 0 := by
  obtain ⟨ξ, hξ1, hDξ⟩ := exists_norm_eq_one_norm_apply_eq hD
  have hDpos : 0 < ‖D‖ := norm_pos_iff.mpr hD
  have heig := conjTranspose_mul_self_apply_eq hξ1 hDξ
  refine ⟨(((‖D‖ ^ 2)⁻¹ : ℝ) : 𝕜) • Dᴴ, ?_, ?_⟩
  · rw [norm_smul, norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),
      l2_opNorm_conjTranspose, one_div, mul_inv, inv_inv, sq, mul_assoc,
      mul_inv_cancel₀ hDpos.ne', mul_one]
  · -- `M(Dξ) = ξ`, so `(I − DM)(Dξ) = 0` with `Dξ ≠ 0`.
    have hMD : toEuclideanLin ((((‖D‖ ^ 2)⁻¹ : ℝ) : 𝕜) • Dᴴ) (toEuclideanLin D ξ) = ξ := by
      rw [map_smul, LinearMap.smul_apply, ← LinearMap.comp_apply, ← toLpLin_mul_same, heig,
        smul_smul, ← ofReal_mul, inv_mul_cancel₀ (pow_pos hDpos 2).ne', ofReal_one, one_smul]
    have hz : toEuclideanLin (1 - D * ((((‖D‖ ^ 2)⁻¹ : ℝ) : 𝕜) • Dᴴ))
        (toEuclideanLin D ξ) = 0 := by
      rw [map_sub, toLpLin_one, LinearMap.sub_apply, LinearMap.id_apply, toLpLin_mul_same,
        LinearMap.comp_apply, hMD, sub_self]
    refine exists_mulVec_eq_zero_iff.mp ⟨WithLp.ofLp (toEuclideanLin D ξ), fun h ↦ ?_, ?_⟩
    · have h0 : toEuclideanLin D ξ = 0 := congrArg (WithLp.toLp 2) h
      rw [h0, norm_zero] at hDξ
      exact hDpos.ne hDξ
    · have h' := congrArg WithLp.ofLp hz
      rw [ofLp_toLpLin, toLin'_apply] at h'
      exact h'

namespace LinearSystem

/-- The feedback determinant identity `det(zI − A_M) · det(I − DM) = det(zI − A) · det(I − G(z)M)`,
for admissible `M` and `z` with `zI − A` invertible. -/
theorem det_smul_sub_loopShift_mul_det (S : LinearSystem ℂ m n p)
    {M : Matrix (Fin m) (Fin p) ℂ} (hM : M ∈ admissibleFeedback S.D) {z : ℂ}
    (hz : IsUnit (z • 1 - S.A).det) :
    (z • 1 - (S.loopShift M).A).det * (1 - S.D * M).det =
      (z • 1 - S.A).det * (1 - S.transferFunction z * M).det := by
  have hQ : IsUnit (1 - S.D * M).det := isUnit_iff_ne_zero.mpr (mem_admissibleFeedback.mp hM)
  rw [loopShift_A, sub_add_eq_sub_sub, transferFunction]
  generalize S.B = B
  generalize S.C = C
  generalize S.D = D at hQ ⊢
  generalize z • 1 - S.A = Z at hz ⊢
  have hZi : Z * Z⁻¹ = 1 := mul_nonsing_inv _ hz
  have hQi : (1 - D * M)⁻¹ * (1 - D * M) = 1 := nonsing_inv_mul _ hQ
  -- `zI − A_M = (zI − A)(I − (zI − A)⁻¹BM(I − DM)⁻¹C)`.
  have h1 : Z - B * M * (1 - D * M)⁻¹ * C =
      Z * (1 - Z⁻¹ * B * (M * (1 - D * M)⁻¹ * C)) := by
    rw [Matrix.mul_sub, Matrix.mul_one]
    simp only [← Matrix.mul_assoc, hZi, Matrix.one_mul]
  -- `(I − H M (I − DM)⁻¹)(I − DM) = I − (H + D)M` for `H := C(zI − A)⁻¹B`.
  have h2 : (1 - C * Z⁻¹ * B * (M * (1 - D * M)⁻¹)) * (1 - D * M) =
      1 - (C * Z⁻¹ * B + D) * M := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc (C * Z⁻¹ * B) (M * (1 - D * M)⁻¹),
      Matrix.mul_assoc M, hQi, Matrix.mul_one, Matrix.add_mul]
    abel
  calc (Z - B * M * (1 - D * M)⁻¹ * C).det * (1 - D * M).det
      = Z.det * (1 - Z⁻¹ * B * (M * (1 - D * M)⁻¹ * C)).det * (1 - D * M).det := by
        rw [h1, det_mul]
    _ = Z.det * (1 - M * (1 - D * M)⁻¹ * (C * Z⁻¹ * B)).det * (1 - D * M).det := by
        rw [det_one_sub_mul_comm (Z⁻¹ * B) (M * (1 - D * M)⁻¹ * C)]
        simp only [Matrix.mul_assoc]
    _ = Z.det * (1 - C * Z⁻¹ * B * (M * (1 - D * M)⁻¹)).det * (1 - D * M).det := by
        rw [det_one_sub_mul_comm (M * (1 - D * M)⁻¹) (C * Z⁻¹ * B)]
    _ = Z.det * (1 - (C * Z⁻¹ * B + D) * M).det := by
        rw [mul_assoc, ← det_mul, h2]

end LinearSystem

end LureStability
