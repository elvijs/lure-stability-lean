module

public import LureStability.Conventions
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Schur stability by norm bounds

A matrix is Schur stable exactly when its powers decay geometrically: `‖Aᵗ‖ ≤ c aᵗ` for some
`c > 0` and `a ∈ (0, 1)` (`schurStable_iff_norm_pow_le`). The forward direction applies Gelfand's
formula to the image of `A` over `ℂ`. The backward direction bounds each complex eigenvalue
through one of its eigenvectors, so it needs no comparison of norms over `𝕜` and over `ℂ` beyond
`norm_le_norm_map_toComplex`.
-/

@[expose] public section

open Filter Matrix Topology
open scoped Matrix.Norms.L2Operator

namespace LureStability

variable {𝕜 : Type*} [RCLike 𝕜]

/-- An entry of a matrix is bounded by the matrix's norm. -/
theorem norm_entry_le {m p : ℕ} (M : Matrix (Fin p) (Fin m) 𝕜) (i : Fin p) (j : Fin m) :
    ‖M i j‖ ≤ ‖M‖ := by
  have h := norm_toEuclideanLin_apply_le M (EuclideanSpace.single j 1)
  rw [(EuclideanSpace.orthonormal_single (𝕜 := 𝕜) (ι := Fin m)).1 j, mul_one] at h
  calc ‖M i j‖ = ‖toEuclideanLin M (EuclideanSpace.single j 1) i‖ := by
        simp [Matrix.toLpLin_apply]
    _ ≤ ‖toEuclideanLin M (EuclideanSpace.single j 1)‖ := PiLp.norm_apply_le _ i
    _ ≤ ‖M‖ := h

/-- The norm of a matrix is at most the norm of its image over `ℂ`. -/
theorem norm_le_norm_map_toComplex {m p : ℕ} (M : Matrix (Fin p) (Fin m) 𝕜) :
    ‖M‖ ≤ ‖M.map (toComplex 𝕜)‖ := by
  rw [l2_opNorm_le_iff M (norm_nonneg _)]
  intro x
  let x' : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 (toComplex 𝕜 ∘ WithLp.ofLp x)
  have hx : ‖x'‖ = ‖x‖ := by
    simp [x', EuclideanSpace.norm_eq]
  have hMx : ‖toEuclideanLin M x‖ = ‖toEuclideanLin (M.map (toComplex 𝕜)) x'‖ := by
    simp only [EuclideanSpace.norm_eq, x', Matrix.toLpLin_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [← RingHom.map_mulVec]
  rw [hMx, ← hx]
  exact norm_toEuclideanLin_apply_le _ x'

/-- Every complex eigenvalue of a matrix has an eigenvector. -/
theorem exists_mulVec_eq_smul_of_mem_spectrum {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} {z : ℂ}
    (hz : z ∈ spectrum ℂ M) : ∃ v : Fin n → ℂ, v ≠ 0 ∧ M *ᵥ v = z • v := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hz
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  refine ⟨v, hv0, ?_⟩
  rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
    sub_eq_zero] at hv
  exact hv.symm

/-- Schur stability means geometric decay of the powers: `‖Aᵗ‖ ≤ c aᵗ` for some `c > 0` and
`a ∈ (0, 1)`. -/
theorem schurStable_iff_norm_pow_le {n : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜} :
    SchurStable A ↔ ∃ c > 0, ∃ a ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℕ, ‖A ^ t‖ ≤ c * a ^ t := by
  have map_pow' : ∀ t, (A ^ t).map (toComplex 𝕜) = A.map (toComplex 𝕜) ^ t := fun t ↦ by
    simpa using map_pow (toComplex 𝕜).mapMatrix A t
  constructor
  · intro h
    have hg : gelfandRadius (A.map (toComplex 𝕜)) < 1 := by
      rw [SchurStable, spectrum.spectralRadius_eq_gelfandRadius] at h
      exact ENNReal.ofReal_lt_one.mp h
    obtain ⟨a, hga, ha1⟩ := exists_between hg
    obtain ⟨c, hc, hbound⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt _ hga
    refine ⟨c, hc, a, ⟨(gelfandRadius_nonneg _).trans_lt hga, ha1⟩, fun t ↦ ?_⟩
    calc ‖A ^ t‖ ≤ ‖(A ^ t).map (toComplex 𝕜)‖ := norm_le_norm_map_toComplex _
      _ = ‖A.map (toComplex 𝕜) ^ t‖ := by rw [map_pow']
      _ ≤ c * a ^ t := hbound t
  · rintro ⟨c, hc, a, ⟨ha0, ha1⟩, hbound⟩
    rw [schurStable_iff]
    intro z hz
    obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_smul_of_mem_spectrum hz
    have hpow : ∀ t, A.map (toComplex 𝕜) ^ t *ᵥ v = z ^ t • v := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [pow_succ, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, ih, smul_smul, pow_succ']
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv0
    have : Nonempty (Fin n) := ⟨j⟩
    obtain ⟨i, hi⟩ := Finite.exists_max fun k ↦ ‖v k‖
    have hvi : 0 < ‖v i‖ := (norm_pos_iff.mpr hj).trans_le (hi j)
    have key : ∀ t, ‖z‖ ^ t ≤ n * (c * a ^ t) := by
      intro t
      have hentry : ∀ k, ‖(A.map (toComplex 𝕜) ^ t) i k‖ ≤ c * a ^ t := fun k ↦ by
        rw [← map_pow', Matrix.map_apply, norm_toComplex]
        exact (norm_entry_le _ i k).trans (hbound t)
      have : ‖z‖ ^ t * ‖v i‖ ≤ n * (c * a ^ t) * ‖v i‖ := by
        calc ‖z‖ ^ t * ‖v i‖ = ‖(A.map (toComplex 𝕜) ^ t *ᵥ v) i‖ := by
              rw [hpow, Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow]
          _ ≤ ∑ k, ‖(A.map (toComplex 𝕜) ^ t) i k‖ * ‖v k‖ := by
              simp only [Matrix.mulVec, dotProduct]
              exact (norm_sum_le _ _).trans (le_of_eq (by simp))
          _ ≤ ∑ _k : Fin n, c * a ^ t * ‖v i‖ :=
              Finset.sum_le_sum fun k _ ↦ mul_le_mul (hentry k) (hi k) (norm_nonneg _)
                (by positivity)
          _ = n * (c * a ^ t) * ‖v i‖ := by simp [mul_assoc]
      exact le_of_mul_le_mul_right this hvi
    by_contra hz1
    replace hz1 := not_lt.mp hz1
    have hlim : Tendsto (fun t : ℕ ↦ (n : ℝ) * (c * a ^ t)) atTop (𝓝 0) := by
      have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one ha0.le ha1).const_mul c
      simpa using h1.const_mul (n : ℝ)
    obtain ⟨t, ht⟩ := (hlim.eventually (gt_mem_nhds one_pos)).exists
    exact absurd ((one_le_pow₀ hz1).trans (key t)) (not_le.mpr ht)

end LureStability
