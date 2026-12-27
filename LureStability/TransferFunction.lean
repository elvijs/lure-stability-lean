module

public import LureStability.LoopShift

/-!
# Transfer functions

The transfer function `G(z) = C(zI − A)⁻¹B + D` of Definition 2.1.1, the Hardy norm of
Definition 2.2.2 for transfer functions, Definition 3.2.1 in state-space form, and the
transfer-function parts of Section 3.1.

* Transfer functions are evaluated at complex `z`, so `LinearSystem.transferFunction` is defined
  for complex systems, and a system over `𝕜` uses its complexification
  `LinearSystem.complexify`. Where `zI − A` is singular, Lean's matrix inverse is `0`, so
  statements assume `zI − A` invertible where it matters.
* Definition 2.2.2 enters through the norm `‖G‖_H∞ = sup_{|z| > 1} ‖G(z)‖`. `hInfNorm` takes it
  in `[0, ∞]`, so an unbounded `G` has norm `∞`, and `hInfNorm_le_ofReal_iff` turns
  `‖G‖_H∞ ≤ c` into `‖G(z)‖ ≤ c` for all `|z| > 1`.
* `feedbackShift G K` is `G^K := (I − GK)⁻¹G`, pointwise (p. 31).
* Definition 3.2.1 is taken in state-space form (`LinearSystem.stabilizingFeedback`): `K ∈ S_C(G)`
  when `K` is admissible for the complexified system and `A_K` is Schur stable, for complex `K`
  (Finding F1). For stabilizable and detectable systems this is the thesis's
  `{K ∈ A_C(D) : G^K ∈ H∞}` by Lemma 3.2.2, a cited result.
* Lemma 3.1.3 is `inv_one_sub_mul_mul`: `(I − XK)⁻¹X = X(I − KX)⁻¹` for every `X`. When `I − XK`
  is singular, so is `I − KX` (Lemma 3.1.2), and both sides are `0`.
* Lemma 3.1.4 (b) is `LinearSystem.transferFunction_loopShift`: for admissible `K` and `z` with
  `zI − A` and `zI − A_K` invertible, `I − G(z)K` is invertible and the loop-shifted system has
  transfer function `G^K(z)`. The proof uses the frequency-domain equations `zξ = Aξ + Bw` and
  Lemma 3.1.4 (a) instead of the thesis's calculation.
* The second part of Lemma 3.1.5 is `feedbackShift_feedbackShift`: `(G^K)^M = G^{K+M}` wherever
  `I − G(z)K` is invertible.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator ENNReal

namespace LureStability

variable {𝕜 : Type*} [RCLike 𝕜] {m n p : ℕ}

namespace LinearSystem

/-- The complexification of `(A, B, C, D)`: the same matrices, over `ℂ`. -/
noncomputable def complexify (S : LinearSystem 𝕜 m n p) : LinearSystem ℂ m n p where
  A := S.A.map (toComplex 𝕜)
  B := S.B.map (toComplex 𝕜)
  C := S.C.map (toComplex 𝕜)
  D := S.D.map (toComplex 𝕜)

/-- A complex system is its own complexification. -/
theorem complexify_complex (S : LinearSystem ℂ m n p) : S.complexify = S := by
  cases S
  simp [complexify, toComplex_complex]

/-- The transfer function `G(z) := C(zI − A)⁻¹B + D` of a complex system. -/
noncomputable def transferFunction (S : LinearSystem ℂ m n p) (z : ℂ) :
    Matrix (Fin p) (Fin m) ℂ :=
  S.C * (z • 1 - S.A)⁻¹ * S.B + S.D

/-- Definition 3.2.1 in state-space form: `S_C(G)` is the set of complex `K` that are admissible
for the complexified system and make its loop-shifted state matrix `A_K` Schur stable. -/
def stabilizingFeedback (S : LinearSystem 𝕜 m n p) : Set (Matrix (Fin m) (Fin p) ℂ) :=
  {K | K ∈ admissibleFeedback S.complexify.D ∧ SchurStable (S.complexify.loopShift K).A}

@[simp] theorem mem_stabilizingFeedback {S : LinearSystem 𝕜 m n p}
    {K : Matrix (Fin m) (Fin p) ℂ} :
    K ∈ S.stabilizingFeedback ↔
      K ∈ admissibleFeedback S.complexify.D ∧ SchurStable (S.complexify.loopShift K).A :=
  Iff.rfl

end LinearSystem

/-- `G^K := (I − GK)⁻¹G`, pointwise (p. 31). -/
noncomputable def feedbackShift (G : ℂ → Matrix (Fin p) (Fin m) ℂ)
    (K : Matrix (Fin m) (Fin p) ℂ) (z : ℂ) : Matrix (Fin p) (Fin m) ℂ :=
  (1 - G z * K)⁻¹ * G z

/-- Definition 2.2.2 for functions `G : ℂ → ℂ^{p×m}`: the Hardy norm
`‖G‖_H∞ := sup_{|z| > 1} ‖G(z)‖`, in `[0, ∞]`. -/
noncomputable def hInfNorm (G : ℂ → Matrix (Fin p) (Fin m) ℂ) : ℝ≥0∞ :=
  ⨆ (z : ℂ) (_ : 1 < ‖z‖), ‖G z‖ₑ

/-- `‖G‖_H∞ ≤ c` exactly when `‖G(z)‖ ≤ c` for all `|z| > 1`. -/
theorem hInfNorm_le_ofReal_iff {G : ℂ → Matrix (Fin p) (Fin m) ℂ} {c : ℝ} (hc : 0 ≤ c) :
    hInfNorm G ≤ ENNReal.ofReal c ↔ ∀ z : ℂ, 1 < ‖z‖ → ‖G z‖ ≤ c := by
  simp only [hInfNorm, iSup_le_iff]
  refine forall₂_congr fun z _ ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hc]

/-- Lemma 3.1.3, pointwise: `(I − XK)⁻¹X = X(I − KX)⁻¹`. If `I − XK` is singular then so is
`I − KX` (Lemma 3.1.2), and both sides are `0`. -/
theorem inv_one_sub_mul_mul {R : Type*} [CommRing R] (X : Matrix (Fin p) (Fin m) R)
    (K : Matrix (Fin m) (Fin p) R) : (1 - X * K)⁻¹ * X = X * (1 - K * X)⁻¹ := by
  by_cases h : IsUnit (1 - X * K).det
  · have h' : IsUnit (1 - K * X).det := by rwa [det_one_sub_mul_comm] at h
    have key : (1 - X * K) * X = X * (1 - K * X) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    calc (1 - X * K)⁻¹ * X = (1 - X * K)⁻¹ * X * ((1 - K * X) * (1 - K * X)⁻¹) := by
          rw [mul_nonsing_inv _ h', Matrix.mul_one]
      _ = (1 - X * K)⁻¹ * ((1 - X * K) * X) * (1 - K * X)⁻¹ := by
          rw [key]
          simp only [Matrix.mul_assoc]
      _ = X * (1 - K * X)⁻¹ := by
          rw [← Matrix.mul_assoc _ _ X, nonsing_inv_mul _ h, Matrix.one_mul]
  · have h' : ¬IsUnit (1 - K * X).det := by rwa [det_one_sub_mul_comm] at h
    rw [nonsing_inv_apply_not_isUnit _ h, nonsing_inv_apply_not_isUnit _ h', Matrix.zero_mul,
      Matrix.mul_zero]

/-- The second part of Lemma 3.1.5, pointwise: `(G^K)^M = G^{K+M}` wherever `I − G(z)K` is
invertible. -/
theorem feedbackShift_feedbackShift (G : ℂ → Matrix (Fin p) (Fin m) ℂ)
    (K M : Matrix (Fin m) (Fin p) ℂ) {z : ℂ} (hz : IsUnit (1 - G z * K).det) :
    feedbackShift (feedbackShift G K) M z = feedbackShift G (K + M) z := by
  simp only [feedbackShift]
  generalize G z = X at hz ⊢
  -- `I − (I − XK)⁻¹XM = (I − XK)⁻¹(I − X(K + M))`, as in the thesis.
  have h1 : 1 - (1 - X * K)⁻¹ * X * M = (1 - X * K)⁻¹ * (1 - X * (K + M)) := by
    calc 1 - (1 - X * K)⁻¹ * X * M
        = (1 - X * K)⁻¹ * (1 - X * K) - (1 - X * K)⁻¹ * (X * M) := by
          rw [nonsing_inv_mul _ hz, Matrix.mul_assoc]
      _ = (1 - X * K)⁻¹ * (1 - X * (K + M)) := by
          rw [← Matrix.mul_sub, Matrix.mul_add, sub_sub]
  rw [h1, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hz, Matrix.mul_assoc,
    ← Matrix.mul_assoc (1 - X * K), mul_nonsing_inv _ hz, Matrix.one_mul]

/-- If `zI − A` is invertible, `ξ := (zI − A)⁻¹b` solves `zξ = Aξ + b`. -/
theorem smul_inv_apply_eq {A : Matrix (Fin n) (Fin n) ℂ} {z : ℂ} (hz : IsUnit (z • 1 - A).det)
    (b : EuclideanSpace ℂ (Fin n)) :
    z • toEuclideanLin (z • 1 - A)⁻¹ b =
      toEuclideanLin A (toEuclideanLin (z • 1 - A)⁻¹ b) + b := by
  have h : toEuclideanLin (z • 1 - A) (toEuclideanLin (z • 1 - A)⁻¹ b) = b := by
    rw [← LinearMap.comp_apply, ← toLpLin_mul_same, mul_nonsing_inv _ hz, toLpLin_one,
      LinearMap.id_apply]
  generalize toEuclideanLin (z • 1 - A)⁻¹ b = x at h ⊢
  rw [map_sub, map_smul, toLpLin_one, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply] at h
  rw [← h, add_sub_cancel]

namespace LinearSystem

variable (S : LinearSystem ℂ m n p)

/-- The transfer function in the frequency domain: at `z` with `zI − A` invertible, if
`zξ = Aξ + Bw` then `G(z)w = Cξ + Dw`. -/
theorem transferFunction_apply {z : ℂ} (hz : IsUnit (z • 1 - S.A).det)
    {ξ : EuclideanSpace ℂ (Fin n)} {w : EuclideanSpace ℂ (Fin m)}
    (h : z • ξ = toEuclideanLin S.A ξ + toEuclideanLin S.B w) :
    toEuclideanLin (S.transferFunction z) w = toEuclideanLin S.C ξ + toEuclideanLin S.D w := by
  have hξ : toEuclideanLin (z • 1 - S.A) ξ = toEuclideanLin S.B w := by
    rw [map_sub, map_smul, toLpLin_one, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, h, add_sub_cancel_left]
  have hξ' : ξ = toEuclideanLin (z • 1 - S.A)⁻¹ (toEuclideanLin S.B w) := by
    rw [← hξ, ← LinearMap.comp_apply, ← toLpLin_mul_same, nonsing_inv_mul _ hz, toLpLin_one,
      LinearMap.id_apply]
  rw [transferFunction, map_add, LinearMap.add_apply, toLpLin_mul_same, toLpLin_mul_same,
    LinearMap.comp_apply, LinearMap.comp_apply, ← hξ']

/-- For admissible `K` and `z` with `zI − A` and `zI − A_K` invertible, the loop-shifted transfer
function `H := C_K(zI − A_K)⁻¹B_K + D_K` satisfies `(I − G(z)K)H = G(z)`. -/
theorem one_sub_transferFunction_mul_mul {K : Matrix (Fin m) (Fin p) ℂ}
    (hK : K ∈ admissibleFeedback S.D) {z : ℂ} (hz : IsUnit (z • 1 - S.A).det)
    (hzK : IsUnit (z • 1 - (S.loopShift K).A).det) :
    (1 - S.transferFunction z * K) * (S.loopShift K).transferFunction z =
      S.transferFunction z := by
  refine toEuclideanLin.injective (LinearMap.ext fun v ↦ ?_)
  -- The frequency-domain solution of the loop-shifted system with input `v`.
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = toEuclideanLin (z • 1 - (S.loopShift K).A)⁻¹
      (toEuclideanLin (S.loopShift K).B v) := ⟨_, rfl⟩
  have hstepK : z • ξ =
      toEuclideanLin (S.loopShift K).A ξ + toEuclideanLin (S.loopShift K).B v := by
    rw [hξ]
    exact smul_inv_apply_eq hzK _
  obtain ⟨η, hη⟩ : ∃ η, η = toEuclideanLin (S.loopShift K).C ξ +
      toEuclideanLin (S.loopShift K).D v := ⟨_, rfl⟩
  have hGK : toEuclideanLin ((S.loopShift K).transferFunction z) v = η := by
    rw [hη]
    exact (S.loopShift K).transferFunction_apply hzK hstepK
  -- By Lemma 3.1.4 (a), `(ξ, v + Kη, η)` solves the equations of `(A, B, C, D)`.
  have hstep := step_iff_loopShift S hK ξ (z • ξ) (v + toEuclideanLin K η) η
  rw [add_sub_cancel_right] at hstep
  obtain ⟨h1, h2⟩ := hstep.mpr ⟨hstepK, hη⟩
  have hG := S.transferFunction_apply hz h1
  rw [← h2, map_add] at hG
  rw [toLpLin_mul_same, LinearMap.comp_apply, hGK, map_sub, toLpLin_one, LinearMap.sub_apply,
    LinearMap.id_apply, toLpLin_mul_same, LinearMap.comp_apply, sub_eq_iff_eq_add]
  exact hG.symm

/-- Lemma 3.1.4 (b): for admissible `K` and `z` with `zI − A` and `zI − A_K` invertible,
`I − G(z)K` is invertible and the loop-shifted system has transfer function
`G^K(z) = (I − G(z)K)⁻¹G(z)`. -/
theorem transferFunction_loopShift {K : Matrix (Fin m) (Fin p) ℂ}
    (hK : K ∈ admissibleFeedback S.D) {z : ℂ} (hz : IsUnit (z • 1 - S.A).det)
    (hzK : IsUnit (z • 1 - (S.loopShift K).A).det) :
    IsUnit (1 - S.transferFunction z * K).det ∧
      (S.loopShift K).transferFunction z = feedbackShift S.transferFunction K z := by
  have h := S.one_sub_transferFunction_mul_mul hK hz hzK
  -- `(I − G(z)K)(I + G^K(z)K) = I`.
  have hinv : (1 - S.transferFunction z * K) *
      (1 + (S.loopShift K).transferFunction z * K) = 1 := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, h, sub_add_cancel]
  have hdet : IsUnit (1 - S.transferFunction z * K).det := isUnit_det_of_right_inverse hinv
  refine ⟨hdet, ?_⟩
  calc (S.loopShift K).transferFunction z
      = (1 - S.transferFunction z * K)⁻¹ *
          ((1 - S.transferFunction z * K) * (S.loopShift K).transferFunction z) := by
        rw [← Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.one_mul]
    _ = feedbackShift S.transferFunction K z := by
        rw [h, feedbackShift]

end LinearSystem

end LureStability
