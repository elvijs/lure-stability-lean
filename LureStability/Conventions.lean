module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Conventions

How the formalisation represents the thesis's objects. `PLAN.md` lists these conventions, and
the pull request for Stage 0.4 compares them with the thesis.

* The thesis's field `F ∈ {ℝ, ℂ}` is a type `𝕜` with `[RCLike 𝕜]`.
* `Fⁿ` is `EuclideanSpace 𝕜 (Fin n)`. The thesis's inner product `⟨x, y⟩ = ∑ᵢ xᵢ ȳᵢ` is linear in
  `x`, whereas Mathlib's `⟪x, y⟫_𝕜` is linear in `y`, so the thesis's `⟨x, y⟩` is `⟪y, x⟫_𝕜`
  (`inner_swap_eq_sum`).
* A matrix `M : Matrix (Fin p) (Fin m) 𝕜` acts on vectors through `Matrix.toEuclideanLin`. Its norm
  is the operator norm induced by the Euclidean norms, from the scoped instances in
  `Matrix.Norms.L2Operator` (`norm_toEuclideanLin_apply_le`, `l2_opNorm_le_iff`).
* Signals are sequences `ℕ → E`; the thesis's `ℕ₀` is Lean's `ℕ`.
* `toComplex 𝕜` embeds `𝕜` in `ℂ`. A square matrix is Schur stable, the thesis's `σ(A) ⊆ 𝔻`, when
  its image over `ℂ` has spectral radius less than `1` (`SchurStable`), so the complex eigenvalues
  of a real matrix count (`schurStable_iff`).
-/

@[expose] public section

open Matrix
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator NNReal ENNReal

namespace LureStability

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The thesis's inner product `⟨x, y⟩ = ∑ᵢ xᵢ ȳᵢ` is Mathlib's `⟪y, x⟫_𝕜`. -/
theorem inner_swap_eq_sum {n : ℕ} (x y : EuclideanSpace 𝕜 (Fin n)) :
    ⟪y, x⟫_𝕜 = ∑ i, x i * conj (y i) := by
  simp [PiLp.inner_apply]

/-- A matrix acting on a Euclidean vector: `‖M x‖ ≤ ‖M‖ ‖x‖`. -/
theorem norm_toEuclideanLin_apply_le {m p : ℕ} (M : Matrix (Fin p) (Fin m) 𝕜)
    (x : EuclideanSpace 𝕜 (Fin m)) : ‖toEuclideanLin M x‖ ≤ ‖M‖ * ‖x‖ :=
  (toEuclideanLin.trans LinearMap.toContinuousLinearMap M).le_opNorm x

/-- The norm of a matrix is the least `c ≥ 0` with `‖M x‖ ≤ c ‖x‖` for all `x`: the thesis's
`‖M‖ = sup {‖M x‖ : ‖x‖ = 1}`. -/
theorem l2_opNorm_le_iff {m p : ℕ} (M : Matrix (Fin p) (Fin m) 𝕜) {c : ℝ} (hc : 0 ≤ c) :
    ‖M‖ ≤ c ↔ ∀ x, ‖toEuclideanLin M x‖ ≤ c * ‖x‖ :=
  (toEuclideanLin.trans LinearMap.toContinuousLinearMap M).opNorm_le_iff hc

/-- The embedding of `𝕜` in `ℂ`: the inclusion for `ℝ` and the identity for `ℂ`. -/
noncomputable def toComplex (𝕜 : Type*) [RCLike 𝕜] : 𝕜 →+* ℂ where
  toFun z := RCLike.re z + RCLike.im z * Complex.I
  map_one' := by simp
  map_mul' z w := by
    apply Complex.ext <;> simp [RCLike.mul_re, RCLike.mul_im]
  map_zero' := by simp
  map_add' z w := by simp only [map_add, Complex.ofReal_add]; ring

@[simp] theorem toComplex_apply (z : 𝕜) :
    toComplex 𝕜 z = RCLike.re z + RCLike.im z * Complex.I := rfl

theorem toComplex_real : toComplex ℝ = Complex.ofRealHom := by
  ext x
  simp

theorem toComplex_complex : toComplex ℂ = RingHom.id ℂ := by
  ext z
  simp

@[simp] theorem norm_toComplex (z : 𝕜) : ‖toComplex 𝕜 z‖ = ‖z‖ :=
  RCLike.norm_to_complex z

/-- Schur stability, the thesis's `σ(A) ⊆ 𝔻`: the image of `A` over `ℂ` has spectral radius less
than `1`. -/
def SchurStable {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜) : Prop :=
  spectralRadius ℂ (A.map (toComplex 𝕜)) < 1

/-- A matrix is Schur stable exactly when all its complex eigenvalues lie in the open unit
disc. -/
theorem schurStable_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜} :
    SchurStable A ↔ ∀ z ∈ spectrum ℂ (A.map (toComplex 𝕜)), ‖z‖ < 1 := by
  rw [SchurStable, spectralRadius_eq_of_unital]
  constructor
  · intro h z hz
    have : (‖z‖₊ : ℝ≥0∞) < 1 :=
      (le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ (A.map (toComplex 𝕜))) ↦ (‖k‖₊ : ℝ≥0∞))
        z hz).trans_lt h
    exact_mod_cast this
  · intro h
    rcases (spectrum ℂ (A.map (toComplex 𝕜))).eq_empty_or_nonempty with hs | hs
    · simp [hs]
    · obtain ⟨k, hk, hmax⟩ :=
        Set.exists_max_image _ (fun z : ℂ ↦ ‖z‖) (Matrix.finite_spectrum _) hs
      calc ⨆ z ∈ spectrum ℂ (A.map (toComplex 𝕜)), (‖z‖₊ : ℝ≥0∞)
          ≤ ‖k‖₊ := iSup₂_le fun z hz ↦ by exact_mod_cast hmax z hz
        _ < 1 := by exact_mod_cast h k hk

/-- A scalar matrix `a • 1` is Schur stable exactly when `‖a‖ < 1`. -/
theorem schurStable_smul_one_iff {n : ℕ} (a : 𝕜) :
    SchurStable (a • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜)) ↔ ‖a‖ < 1 := by
  have : (a • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜)).map (toComplex 𝕜) =
      algebraMap ℂ _ (toComplex 𝕜 a) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.algebraMap_matrix_apply, hij]
  rw [schurStable_iff, this, spectrum.scalar_eq]
  simp

end LureStability
