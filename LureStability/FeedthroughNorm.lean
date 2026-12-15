module

public import LureStability.BoundedRealQuadraticForm
public import LureStability.SchurStability
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Complex.AbsMax

/-!
# The norm of the loop-shifted feedthrough

Lemma 4.2.4 (p. 48): if `B_C(K, r) ⊆ S_C(G)`, then `‖D^K‖ < 1/r` exactly when `z ↦ ‖G^K(z)‖`
is not the constant `1/r` on `|z| > 1` (`norm_loopShift_D_lt_iff`).

The thesis applies the maximum modulus principle to `w ↦ ⟨G^K(1/w)ξ, μ⟩` on the unit disc. Lean
applies it to the matrix-valued `w ↦ wC(I − wA)⁻¹B + D` directly
(`LinearSystem.transferFunctionInv`), which equals `G(1/w)` for `w ≠ 0` and `D` at `w = 0`.
Mathlib's maximum modulus principle holds for functions into any complex normed space.

`D^K` is a matrix over `𝕜`, but `G^K` is computed over `ℂ`. Comparing the two needs
`‖M̃‖ = ‖M‖` for the image `M̃` over `ℂ` of a matrix `M` over `𝕜` (`norm_map_toComplex`). For
`𝕜 = ℂ` every vector is an image. For `𝕜 = ℝ` a complex vector splits as `x̃ + iỹ` with real
`x` and `y`, and `‖M̃(x̃ + iỹ)‖² = ‖Mx‖² + ‖My‖²`.
-/

@[expose] public section

open Filter Matrix RCLike Topology
open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

namespace LureStability

variable {𝕜 : Type*} [RCLike 𝕜] {m n p : ℕ}

/-- `⟨x̃, ỹ⟩ = ⟨x, y⟩` for the images over `ℂ` of `x, y ∈ 𝕜ⁿ`. -/
theorem inner_toComplexVec (x y : EuclideanSpace 𝕜 (Fin n)) :
    ⟪toComplexVec x, toComplexVec y⟫_ℂ = toComplex 𝕜 ⟪x, y⟫_𝕜 := by
  change ∑ i, toComplex 𝕜 (y i) * star (toComplex 𝕜 (x i)) =
    toComplex 𝕜 (∑ i, y i * star (x i))
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, toComplex_star]

theorem im_toComplex (z : 𝕜) : (toComplex 𝕜 z).im = im z := by
  simp

/-- For `𝕜 = ℝ`, `‖x̃ + iỹ‖² = ‖x‖² + ‖y‖²`. -/
theorem norm_toComplexVec_add_I_smul_sq (him : ∀ z : 𝕜, im z = 0)
    (x y : EuclideanSpace 𝕜 (Fin n)) :
    ‖toComplexVec x + Complex.I • toComplexVec y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [norm_add_sq (𝕜 := ℂ), inner_smul_right, inner_toComplexVec, RCLike.re_to_complex,
    Complex.I_mul_re, im_toComplex, him, neg_zero, mul_zero, add_zero, norm_smul, Complex.norm_I,
    one_mul, norm_toComplexVec, norm_toComplexVec]

/-- Complexification preserves the norm of a matrix. -/
theorem norm_map_toComplex (M : Matrix (Fin p) (Fin m) 𝕜) : ‖M.map (toComplex 𝕜)‖ = ‖M‖ := by
  refine le_antisymm ?_ (norm_le_norm_map_toComplex M)
  rw [l2_opNorm_le_iff _ (norm_nonneg _)]
  intro v
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI | hI
  · -- `𝕜 = ℝ`: split `v` into its real and imaginary parts.
    have him : ∀ z : 𝕜, im z = 0 := fun z ↦ by
      rw [← RCLike.re_add_im z, hI, mul_zero, add_zero, RCLike.ofReal_im]
    obtain ⟨a, ha⟩ : ∃ a : EuclideanSpace 𝕜 (Fin m), ∀ j, a j = ((v j).re : 𝕜) :=
      ⟨WithLp.toLp 2 fun j ↦ ((v j).re : 𝕜), fun _ ↦ rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : EuclideanSpace 𝕜 (Fin m), ∀ j, b j = ((v j).im : 𝕜) :=
      ⟨WithLp.toLp 2 fun j ↦ ((v j).im : 𝕜), fun _ ↦ rfl⟩
    have hv : v = toComplexVec a + Complex.I • toComplexVec b := by
      ext j
      simp [ha, hb, toComplexVec_apply, mul_comm Complex.I]
    have hMv : toEuclideanLin (M.map (toComplex 𝕜)) v =
        toComplexVec (toEuclideanLin M a) + Complex.I • toComplexVec (toEuclideanLin M b) := by
      rw [hv, map_add, map_smul, ← toComplexVec_toEuclideanLin, ← toComplexVec_toEuclideanLin]
    have h1 := norm_toComplexVec_add_I_smul_sq him (toEuclideanLin M a) (toEuclideanLin M b)
    have h2 := norm_toComplexVec_add_I_smul_sq him a b
    rw [← hMv] at h1
    rw [← hv] at h2
    have ha2 := pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_apply_le M a) 2
    have hb2 := pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_apply_le M b) 2
    rw [mul_pow] at ha2 hb2
    have hsq : ‖toEuclideanLin (M.map (toComplex 𝕜)) v‖ ^ 2 ≤ (‖M‖ * ‖v‖) ^ 2 := by
      rw [h1, mul_pow, h2, mul_add]
      linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq
  · -- `𝕜 = ℂ`: `v` is the image of a vector over `𝕜`.
    obtain ⟨w, hw⟩ : ∃ w : EuclideanSpace 𝕜 (Fin m), ∀ j, w j = fromComplex 𝕜 (v j) :=
      ⟨WithLp.toLp 2 fun j ↦ fromComplex 𝕜 (v j), fun _ ↦ rfl⟩
    have hv : toComplexVec w = v := by
      ext j
      rw [toComplexVec_apply, hw, fromComplex, map_add, map_mul, toComplex_ofReal,
        toComplex_ofReal, toComplex_apply, RCLike.I_re, hI]
      simp
    rw [← hv, ← toComplexVec_toEuclideanLin, norm_toComplexVec, norm_toComplexVec]
    exact norm_toEuclideanLin_apply_le M w

/-- `X ↦ CXB` is differentiable. -/
theorem differentiable_mul_mul {k l : ℕ} (C : Matrix (Fin p) (Fin k) ℂ)
    (B : Matrix (Fin l) (Fin m) ℂ) :
    Differentiable ℂ fun X : Matrix (Fin k) (Fin l) ℂ ↦ C * X * B := by
  let L : Matrix (Fin k) (Fin l) ℂ →ₗ[ℂ] Matrix (Fin p) (Fin m) ℂ :=
    { toFun := fun X ↦ C * X * B
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
  exact (LinearMap.toContinuousLinearMap L).differentiable

/-- For Schur stable `A` and `|w| < 1`, `I − wA` is invertible. -/
theorem isUnit_det_one_sub_smul {A : Matrix (Fin n) (Fin n) ℂ} (hA : SchurStable A) {w : ℂ}
    (hw : ‖w‖ < 1) : IsUnit (1 - w • A).det := by
  rcases eq_or_ne w 0 with rfl | hw0
  · simp
  have h : (1 : Matrix (Fin n) (Fin n) ℂ) - w • A = w • (w⁻¹ • 1 - A) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hw0, one_smul]
  rw [h, det_smul, isUnit_iff_ne_zero]
  refine mul_ne_zero (pow_ne_zero _ hw0) (schurStable_iff_det.mp hA _ ?_)
  rw [norm_inv]
  exact (one_le_inv₀ (norm_pos_iff.mpr hw0)).mpr hw.le

namespace LinearSystem

variable (T : LinearSystem ℂ m n p)

/-- `H(w) := wC(I − wA)⁻¹B + D`, the transfer function in the variable `w = 1/z`: `H(w) = G(1/w)`
for `w ≠ 0`, and `H(0) = D`. -/
noncomputable def transferFunctionInv (w : ℂ) : Matrix (Fin p) (Fin m) ℂ :=
  w • (T.C * (1 - w • T.A)⁻¹ * T.B) + T.D

theorem transferFunctionInv_zero : T.transferFunctionInv 0 = T.D := by
  simp [transferFunctionInv]

theorem transferFunction_inv {w : ℂ} (hw0 : w ≠ 0) (hdet : IsUnit (1 - w • T.A).det) :
    T.transferFunction w⁻¹ = T.transferFunctionInv w := by
  have h : w⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ) - T.A = w⁻¹ • (1 - w • T.A) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hw0, one_smul]
  have hinv : (w⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ) - T.A)⁻¹ = w • (1 - w • T.A)⁻¹ := by
    rw [h]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hw0, one_smul,
      mul_nonsing_inv _ hdet]
  rw [transferFunction, hinv, Matrix.mul_smul, Matrix.smul_mul]
  rfl

/-- For Schur stable `A`, `H` is complex differentiable on the unit disc. -/
theorem differentiableOn_transferFunctionInv (hA : SchurStable T.A) :
    DifferentiableOn ℂ T.transferFunctionInv (Metric.ball 0 1) := by
  intro w hw
  have hunit : IsUnit (1 - w • T.A) :=
    (isUnit_iff_isUnit_det _).mpr (isUnit_det_one_sub_smul hA (mem_ball_zero_iff.mp hw))
  have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - w • T.A) w :=
    (differentiableAt_const _).sub (differentiableAt_id.smul_const T.A)
  have h2 := (differentiable_mul_mul T.C T.B _).comp w (h1.inverse hunit)
  have h3 : DifferentiableAt ℂ
      (fun w : ℂ ↦ w • (T.C * Ring.inverse (1 - w • T.A) * T.B) + T.D) w :=
    (differentiableAt_id.smul h2).add_const T.D
  refine DifferentiableAt.differentiableWithinAt ?_
  change DifferentiableAt ℂ (fun w : ℂ ↦ w • (T.C * (1 - w • T.A)⁻¹ * T.B) + T.D) w
  simp only [nonsing_inv_eq_ringInverse]
  exact h3

/-- Lemma 4.2.4 for a complex system with Schur stable `A` and `‖G(z)‖ ≤ c` for all `|z| > 1`:
`‖D‖ < c` exactly when `‖G(z)‖ ≠ c` for some `|z| > 1`. -/
theorem norm_D_lt_iff (hA : SchurStable T.A) {c : ℝ}
    (hG : ∀ z : ℂ, 1 < ‖z‖ → ‖T.transferFunction z‖ ≤ c) :
    ‖T.D‖ < c ↔ ∃ z : ℂ, 1 < ‖z‖ ∧ ‖T.transferFunction z‖ ≠ c := by
  constructor
  · intro hD
    by_contra h
    push Not at h
    have hDc : ‖T.D‖ = c := by
      refine tendsto_nhds_unique T.tendsto_transferFunction_cobounded.norm ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 1] with z hz
      exact (h z hz).symm
    exact hD.ne hDc
  · rintro ⟨z₁, hz₁, hne⟩
    refine lt_of_le_of_ne (T.norm_D_le hG) fun hDc ↦ hne ?_
    -- `‖H‖ ≤ c` on the unit disc, with equality at `0`.
    have hle : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖T.transferFunctionInv w‖ ≤ c := by
      intro w hw
      rw [mem_ball_zero_iff] at hw
      rcases eq_or_ne w 0 with rfl | hw0
      · rw [transferFunctionInv_zero, hDc]
      · rw [← T.transferFunction_inv hw0 (isUnit_det_one_sub_smul hA hw)]
        refine hG _ ?_
        rw [norm_inv]
        exact (one_lt_inv₀ (norm_pos_iff.mpr hw0)).mpr hw
    have hmax : IsMaxOn (norm ∘ T.transferFunctionInv) (Metric.ball 0 1) 0 := by
      refine isMaxOn_iff.mpr fun w hw ↦ ?_
      simp only [Function.comp_apply, transferFunctionInv_zero, hDc]
      exact hle w hw
    have heq := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
      (convex_ball (0 : ℂ) 1).isPreconnected Metric.isOpen_ball
      (T.differentiableOn_transferFunctionInv hA) (Metric.mem_ball_self one_pos) hmax
    have hz₁0 : z₁ ≠ 0 := norm_pos_iff.mp (one_pos.trans hz₁)
    have hw₁ : ‖z₁⁻¹‖ < 1 := by
      rw [norm_inv]
      exact inv_lt_one_of_one_lt₀ hz₁
    have h1 := heq (mem_ball_zero_iff.mpr hw₁)
    simp only [Function.comp_apply, Function.const_apply, transferFunctionInv_zero] at h1
    rw [← T.transferFunction_inv (inv_ne_zero hz₁0) (isUnit_det_one_sub_smul hA hw₁), inv_inv,
      hDc] at h1
    exact h1

end LinearSystem

/-- Lemma 4.2.4: if `B_C(K, r) ⊆ S_C(G)`, then `‖D^K‖ < 1/r` exactly when `‖G^K(z)‖ ≠ 1/r` for
some `|z| > 1`, that is, when `z ↦ ‖G^K(z)‖` is not the constant `1/r` on `|z| > 1`. -/
theorem norm_loopShift_D_lt_iff (S : LinearSystem 𝕜 m n p) (K : Matrix (Fin m) (Fin p) 𝕜)
    {r : ℝ} (hr : 0 < r) (hball : Metric.ball (K.map (toComplex 𝕜)) r ⊆ S.stabilizingFeedback) :
    ‖(S.loopShift K).D‖ < 1 / r ↔ ∃ z : ℂ, 1 < ‖z‖ ∧
      ‖(S.complexify.loopShift (K.map (toComplex 𝕜))).transferFunction z‖ ≠ 1 / r := by
  obtain ⟨hKc, hG⟩ := (S.ball_subset_stabilizingFeedback_iff_hInfNorm_le _ hr).mp hball
  obtain ⟨hKadm, hKstab⟩ := LinearSystem.mem_stabilizingFeedback.mp hKc
  have hK : K ∈ admissibleFeedback S.D := mem_admissibleFeedback_of_map hKadm
  have hnorm : ‖(S.complexify.loopShift (K.map (toComplex 𝕜))).D‖ = ‖(S.loopShift K).D‖ := by
    rw [← S.complexify_loopShift hK]
    exact norm_map_toComplex _
  rw [← hnorm]
  exact LinearSystem.norm_D_lt_iff _ hKstab
    ((hInfNorm_le_ofReal_iff (one_div_pos.mpr hr).le).mp hG)

end LureStability
