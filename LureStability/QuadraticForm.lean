module

public import LureStability.Conventions
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.RCLike.Lemmas

/-!
# Quadratic forms of positive semi-definite matrices

Lemma 2.2.1 (p. 20): for a positive semi-definite `P = P*` and `V(ξ) := ⟨Pξ, ξ⟩`, which is
`Re ⟪ξ, P ξ⟫` in Mathlib's notation,

* `V⁻¹(0) = ker P` (`re_inner_eq_zero_iff_of_posSemidef`), and
* some projection `Π` with `ker Π = ker P` and some `c > 0` satisfy `V(ξ) ≥ c‖Πξ‖²`
  (`exists_projection_of_posSemidef`).

As in the thesis, `Π` is the orthogonal projection onto `(ker P)⊥`. Where the thesis diagonalises
`P`, the proofs here use the bound `‖Pξ‖² ≤ (‖P‖ + 1) V(ξ)` (`norm_sq_le_of_posSemidef`), and that
a linear map on a finite-dimensional space is bounded below on the orthogonal complement of its
kernel (`exists_norm_starProjection_ker_le`).
-/

@[expose] public section

open Matrix RCLike
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

namespace LureStability

variable {𝕜 : Type*} [RCLike 𝕜]

/-- A linear map `T` on a finite-dimensional space is bounded below on `(ker T)⊥`: with `Π` the
orthogonal projection onto `(ker T)⊥`, `‖Πξ‖ ≤ C ‖Tξ‖` for some `C`. -/
theorem exists_norm_starProjection_ker_le {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →ₗ[𝕜] F) :
    ∃ C : ℝ, ∀ ξ, ‖(LinearMap.ker T)ᗮ.starProjection ξ‖ ≤ C * ‖T ξ‖ := by
  obtain ⟨C, -, hC⟩ := LinearMap.exists_antilipschitzWith (T.comp (LinearMap.ker T)ᗮ.subtype) (by
    rw [LinearMap.ker_eq_bot']
    intro η hη
    exact Submodule.coe_eq_zero.mp ((Submodule.disjoint_def.mp
      (Submodule.orthogonal_disjoint (LinearMap.ker T))) (η : E)
        (LinearMap.mem_ker.mpr (by simpa using hη)) η.2))
  refine ⟨C, fun ξ ↦ ?_⟩
  -- `T` agrees on `ξ` and on its projection, since they differ by an element of `ker T`.
  have hmem := Submodule.sub_starProjection_mem_orthogonal (K := (LinearMap.ker T)ᗮ) ξ
  rw [Submodule.orthogonal_orthogonal, LinearMap.mem_ker, map_sub, sub_eq_zero] at hmem
  have h := hC.le_mul_dist ⟨_, Submodule.starProjection_apply_mem _ ξ⟩ 0
  rw [dist_zero_right, map_zero, dist_zero_right] at h
  rw [hmem]
  exact h

variable {n : ℕ}

/-- For positive semi-definite `P`: `‖Pξ‖² ≤ (‖P‖ + 1) Re ⟪ξ, P ξ⟫`. -/
theorem norm_sq_le_of_posSemidef {P : Matrix (Fin n) (Fin n) 𝕜} (hP : P.PosSemidef)
    (ξ : EuclideanSpace 𝕜 (Fin n)) :
    ‖toEuclideanLin P ξ‖ ^ 2 ≤ (‖P‖ + 1) * re ⟪ξ, toEuclideanLin P ξ⟫_𝕜 := by
  have hT := isPositive_toEuclideanLin_iff.mpr hP
  have hM : 0 < ‖P‖ + 1 := by positivity
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (‖P‖ + 1)⁻¹ := ⟨_, rfl⟩
  have htM : t * (‖P‖ + 1) = 1 := by rw [ht]; exact inv_mul_cancel₀ hM.ne'
  -- `0 ≤ V(ξ − t Pξ)`, expanded with the symmetry of `P`.
  have h0 := hT.re_inner_nonneg_right (ξ - (t : 𝕜) • toEuclideanLin P ξ)
  have hsym : ⟪ξ, toEuclideanLin P (toEuclideanLin P ξ)⟫_𝕜 =
      ⟪toEuclideanLin P ξ, toEuclideanLin P ξ⟫_𝕜 :=
    (hT.isSymmetric ξ (toEuclideanLin P ξ)).symm
  rw [map_sub, map_smul] at h0
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_ofReal,
    hsym, map_sub, re_ofReal_mul, inner_self_eq_norm_sq] at h0
  -- The last term of the expansion is at most `t² (‖P‖ + 1) ‖Pξ‖² = t ‖Pξ‖²`.
  have hd : re ⟪toEuclideanLin P ξ, toEuclideanLin P (toEuclideanLin P ξ)⟫_𝕜 ≤
      (‖P‖ + 1) * ‖toEuclideanLin P ξ‖ ^ 2 :=
    calc _ ≤ ‖toEuclideanLin P ξ‖ * ‖toEuclideanLin P (toEuclideanLin P ξ)‖ :=
          re_inner_le_norm _ _
      _ ≤ ‖toEuclideanLin P ξ‖ * ((‖P‖ + 1) * ‖toEuclideanLin P ξ‖) :=
          mul_le_mul_of_nonneg_left ((norm_toEuclideanLin_apply_le _ _).trans
            (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))) (norm_nonneg _)
      _ = (‖P‖ + 1) * ‖toEuclideanLin P ξ‖ ^ 2 := by ring
  have h2 : t ^ 2 * re ⟪toEuclideanLin P ξ, toEuclideanLin P (toEuclideanLin P ξ)⟫_𝕜 ≤
      t * ‖toEuclideanLin P ξ‖ ^ 2 :=
    calc _ ≤ t ^ 2 * ((‖P‖ + 1) * ‖toEuclideanLin P ξ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hd (sq_nonneg t)
      _ = (t * (‖P‖ + 1)) * (t * ‖toEuclideanLin P ξ‖ ^ 2) := by ring
      _ = t * ‖toEuclideanLin P ξ‖ ^ 2 := by rw [htM, one_mul]
  have h3 : t * ‖toEuclideanLin P ξ‖ ^ 2 ≤ re ⟪ξ, toEuclideanLin P ξ⟫_𝕜 := by linarith
  calc ‖toEuclideanLin P ξ‖ ^ 2 = (‖P‖ + 1) * (t * ‖toEuclideanLin P ξ‖ ^ 2) := by
        rw [← mul_assoc, mul_comm (‖P‖ + 1) t, htM, one_mul]
    _ ≤ (‖P‖ + 1) * re ⟪ξ, toEuclideanLin P ξ⟫_𝕜 := mul_le_mul_of_nonneg_left h3 hM.le

/-- Lemma 2.2.1, first part: `V⁻¹(0) = ker P`, that is, `Re ⟪ξ, P ξ⟫ = 0` exactly when
`Pξ = 0`. -/
theorem re_inner_eq_zero_iff_of_posSemidef {P : Matrix (Fin n) (Fin n) 𝕜} (hP : P.PosSemidef)
    {ξ : EuclideanSpace 𝕜 (Fin n)} :
    re ⟪ξ, toEuclideanLin P ξ⟫_𝕜 = 0 ↔ toEuclideanLin P ξ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, inner_zero_right, map_zero]⟩
  have hle := norm_sq_le_of_posSemidef hP ξ
  rw [h, mul_zero] at hle
  have h0 : ‖toEuclideanLin P ξ‖ ^ 2 = 0 := le_antisymm hle (by positivity)
  exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h0)

/-- Lemma 2.2.1, second part: some projection `Π` with `ker Π = ker P` and some `c > 0` satisfy
`c ‖Πξ‖² ≤ Re ⟪ξ, P ξ⟫`. As in the thesis, `Π` is the orthogonal projection onto `(ker P)⊥`. -/
theorem exists_projection_of_posSemidef {P : Matrix (Fin n) (Fin n) 𝕜} (hP : P.PosSemidef) :
    ∃ Pr : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n), IsIdempotentElem Pr ∧
      LinearMap.ker Pr = LinearMap.ker (toEuclideanLin P) ∧
      ∃ c > 0, ∀ ξ, c * ‖Pr ξ‖ ^ 2 ≤ re ⟪ξ, toEuclideanLin P ξ⟫_𝕜 := by
  obtain ⟨C, hC⟩ := exists_norm_starProjection_ker_le (toEuclideanLin P)
  refine ⟨(LinearMap.ker (toEuclideanLin P))ᗮ.starProjection,
    ContinuousLinearMap.isIdempotentElem_toLinearMap_iff.mpr
      (Submodule.isIdempotentElem_starProjection _),
    (Submodule.ker_starProjection _).trans (Submodule.orthogonal_orthogonal _),
    1 / (C ^ 2 * (‖P‖ + 1) + 1), by positivity, fun ξ ↦ ?_⟩
  have hV := norm_sq_le_of_posSemidef hP ξ
  have hV0 := (isPositive_toEuclideanLin_iff.mpr hP).re_inner_nonneg_right ξ
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (hC ξ) 2
  rw [ContinuousLinearMap.coe_coe, one_div, inv_mul_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hV (sq_nonneg C)]

end LureStability
