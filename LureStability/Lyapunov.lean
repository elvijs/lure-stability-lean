module

public import LureStability.SchurStability
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The discrete Lyapunov equation

If `A` is Schur stable, then `Q := ∑ₜ (Aᵗ)ᴴ Aᵗ` solves `Aᴴ Q A − Q = −I`. It is Hermitian and
satisfies `‖x‖² ≤ Re ⟪x, Q x⟫`, so it is positive definite. The proof of Lemma 2.3.1 uses such
a solution.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

namespace LureStability

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- A Schur stable `A` has a Hermitian solution `Q` of `Aᴴ Q A − Q = −I` with
`‖x‖² ≤ Re ⟪x, Q x⟫` for all `x`: the series `∑ₜ (Aᵗ)ᴴ Aᵗ`. -/
theorem exists_lyapunov_of_schurStable {A : Matrix (Fin n) (Fin n) 𝕜} (hA : SchurStable A) :
    ∃ Q : Matrix (Fin n) (Fin n) 𝕜, Q.IsHermitian ∧ Aᴴ * Q * A - Q = -1 ∧
      ∀ x : EuclideanSpace 𝕜 (Fin n), ‖x‖ ^ 2 ≤ RCLike.re ⟪x, toEuclideanLin Q x⟫_𝕜 := by
  obtain ⟨c, hc, a, ⟨ha0, ha1⟩, hpow⟩ := schurStable_iff_norm_pow_le.mp hA
  set f : ℕ → Matrix (Fin n) (Fin n) 𝕜 := fun t ↦ (A ^ t)ᴴ * A ^ t with hf_def
  have hf : Summable f := by
    refine Summable.of_norm_bounded (g := fun t ↦ c ^ 2 * (a ^ 2) ^ t)
      ((summable_geometric_of_lt_one (by positivity) (by nlinarith)).mul_left _) fun t ↦ ?_
    calc ‖f t‖ ≤ ‖(A ^ t)ᴴ‖ * ‖A ^ t‖ := l2_opNorm_mul _ _
      _ = ‖A ^ t‖ ^ 2 := by rw [l2_opNorm_conjTranspose, sq]
      _ ≤ (c * a ^ t) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hpow t) 2
      _ = c ^ 2 * (a ^ 2) ^ t := by ring
  refine ⟨∑' t, f t, ?_, ?_, fun x ↦ ?_⟩
  · rw [IsHermitian, Matrix.conjTranspose_tsum]
    congr 1
    funext t
    simp [hf_def, Matrix.conjTranspose_mul]
  · have hshift : Aᴴ * (∑' t, f t) * A = ∑' t, f (t + 1) := by
      rw [← hf.tsum_mul_left, ← (hf.mul_left Aᴴ).tsum_mul_right]
      congr 1
      funext t
      simp only [hf_def, pow_succ, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hshift, hf.tsum_eq_zero_add]
    simp [hf_def]
  · let L : Matrix (Fin n) (Fin n) 𝕜 →L[𝕜] 𝕜 := LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ ⟪x, toEuclideanLin M x⟫_𝕜
        map_add' := fun M N ↦ by simp [inner_add_right]
        map_smul' := fun r M ↦ by simp [inner_smul_right] }
    have hterm : ∀ t, RCLike.re (L (f t)) = ‖toEuclideanLin (A ^ t) x‖ ^ 2 := by
      intro t
      simp only [L, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, hf_def,
        toLpLin_mul_same, LinearMap.comp_apply]
      rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
        inner_self_eq_norm_sq]
    have hsum := (hf.hasSum.mapL L).mapL RCLike.reCLM
    simp only [RCLike.reCLM_apply] at hsum
    have h0 := le_hasSum hsum 0 fun t _ ↦ by rw [hterm]; positivity
    rw [hterm] at h0
    simp only [L, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, pow_zero,
      toLpLin_one, LinearMap.id_apply] at h0
    exact h0

/-- A Hermitian matrix with `‖x‖² ≤ Re ⟪x, Q x⟫` for all `x` is positive definite. -/
theorem posDef_of_norm_sq_le {Q : Matrix (Fin n) (Fin n) 𝕜} (hQ : Q.IsHermitian)
    (hle : ∀ x : EuclideanSpace 𝕜 (Fin n), ‖x‖ ^ 2 ≤ RCLike.re ⟪x, toEuclideanLin Q x⟫_𝕜) :
    Q.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos hQ fun x hx ↦ ?_
  have hinner : star x ⬝ᵥ (Q *ᵥ x) = ⟪WithLp.toLp 2 x, toEuclideanLin Q (WithLp.toLp 2 x)⟫_𝕜 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simp [Matrix.toLpLin_apply]
  have hpos : 0 < ‖WithLp.toLp 2 x‖ := norm_pos_iff.mpr (by simpa using hx)
  rw [RCLike.pos_iff, hinner]
  refine ⟨(by positivity : (0 : ℝ) < ‖WithLp.toLp 2 x‖ ^ 2).trans_le (hle _), ?_⟩
  rw [← hinner]
  have hstar := hQ.star_dotProduct_mulVec_comm x x
  rw [← starRingEnd_apply (R := 𝕜)] at hstar
  exact RCLike.conj_eq_iff_im.mp hstar

/-- The discrete Lyapunov equation: a Schur stable `A` has a positive definite `Q` with
`Aᴴ Q A − Q = −I`. -/
theorem exists_posDef_lyapunov_of_schurStable {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : SchurStable A) : ∃ Q : Matrix (Fin n) (Fin n) 𝕜, Q.PosDef ∧ Aᴴ * Q * A - Q = -1 := by
  obtain ⟨Q, hQ, heq, hle⟩ := exists_lyapunov_of_schurStable hA
  exact ⟨Q, posDef_of_norm_sq_le hQ hle, heq⟩

end LureStability
