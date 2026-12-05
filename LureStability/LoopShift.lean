module

public import LureStability.Stabilizability
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Linear output feedback and the loop shift

Section 3.1. Output feedback `v := u − Ky` turns a system `(A, B, C, D)` into the loop-shifted
system `(A_K, B_K, C_K, D_K)` of (3.1.3), provided `I − DK` is invertible, that is, provided `K`
is admissible (Definition 3.1.1, `admissibleFeedback`).

* Lemma 3.1.2 is `mem_admissibleFeedback_comm`, from Mathlib's Sylvester determinant theorem
  `Matrix.det_one_sub_mul_comm`.
* `LinearSystem.loopShift` is (3.1.3).
* Lemma 3.1.4 (a) is `LinearSystem.mem_behaviour_loopShift_iff`, and Lemma 3.1.4 (c) is
  `LinearSystem.stabilizable_and_detectable_loopShift_iff`. The latter is proved from the feedback
  definitions of stabilizability and detectability, not with the Hautus test.
* The first part of Lemma 3.1.5 is `mem_admissibleFeedback_inv_mul_iff`.

Feedback matrices live over the system's field. For a real system, the complex feedback of
Finding F1 is the case `𝕜 = ℂ`, applied to the complexified system.
-/

@[expose] public section

open Matrix

namespace LureStability

variable {𝕜 : Type*} [RCLike 𝕜] {m n p : ℕ}

/-- Admissible output feedback (Definition 3.1.1): `A_C(D) := {K : det(I_p − DK) ≠ 0}`. -/
def admissibleFeedback (D : Matrix (Fin p) (Fin m) 𝕜) : Set (Matrix (Fin m) (Fin p) 𝕜) :=
  {K | (1 - D * K).det ≠ 0}

theorem mem_admissibleFeedback {D : Matrix (Fin p) (Fin m) 𝕜} {K : Matrix (Fin m) (Fin p) 𝕜} :
    K ∈ admissibleFeedback D ↔ (1 - D * K).det ≠ 0 :=
  Iff.rfl

/-- Lemma 3.1.2: `K ∈ A_C(D)` exactly when `D ∈ A_C(K)`. This is Sylvester's determinant theorem
`det(I_p − DK) = det(I_m − KD)`, Mathlib's `Matrix.det_one_sub_mul_comm`. -/
theorem mem_admissibleFeedback_comm {D : Matrix (Fin p) (Fin m) 𝕜}
    {K : Matrix (Fin m) (Fin p) 𝕜} : K ∈ admissibleFeedback D ↔ D ∈ admissibleFeedback K := by
  rw [mem_admissibleFeedback, mem_admissibleFeedback, det_one_sub_mul_comm]

/-- The first part of Lemma 3.1.5: for `K ∈ A_C(D)` and `D^K := (I − DK)⁻¹D`, `M ∈ A_C(D^K)`
exactly when `K + M ∈ A_C(D)`. -/
theorem mem_admissibleFeedback_inv_mul_iff {D : Matrix (Fin p) (Fin m) 𝕜}
    {K M : Matrix (Fin m) (Fin p) 𝕜} (hK : K ∈ admissibleFeedback D) :
    M ∈ admissibleFeedback ((1 - D * K)⁻¹ * D) ↔ K + M ∈ admissibleFeedback D := by
  have hdet : IsUnit (1 - D * K).det := isUnit_iff_ne_zero.mpr (mem_admissibleFeedback.mp hK)
  -- `I − D^K M = (I − DK)⁻¹ (I − D(K + M))`, as in the thesis.
  have heq : 1 - (1 - D * K)⁻¹ * D * M = (1 - D * K)⁻¹ * (1 - D * (K + M)) := by
    calc 1 - (1 - D * K)⁻¹ * D * M
        = (1 - D * K)⁻¹ * (1 - D * K) - (1 - D * K)⁻¹ * D * M := by
          rw [nonsing_inv_mul _ hdet]
      _ = (1 - D * K)⁻¹ * (1 - D * (K + M)) := by
          simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
          abel
  rw [mem_admissibleFeedback, mem_admissibleFeedback, heq, det_mul]
  exact ⟨right_ne_zero_of_mul, mul_ne_zero (isUnit_nonsing_inv_det _ hdet).ne_zero⟩

namespace LinearSystem

/-- The loop-shifted system `(A_K, B_K, C_K, D_K)` of (3.1.3). It is meant for admissible `K`, for
which `I − DK` is invertible. -/
@[simps]
noncomputable def loopShift (S : LinearSystem 𝕜 m n p) (K : Matrix (Fin m) (Fin p) 𝕜) :
    LinearSystem 𝕜 m n p where
  A := S.A + S.B * K * (1 - S.D * K)⁻¹ * S.C
  B := S.B + S.B * K * (1 - S.D * K)⁻¹ * S.D
  C := (1 - S.D * K)⁻¹ * S.C
  D := (1 - S.D * K)⁻¹ * S.D

/-- One step of Lemma 3.1.4 (a): for admissible `K`, the equations of `(A, B, C, D)` hold with
input `w` and output `η` exactly when those of `(A_K, B_K, C_K, D_K)` hold with input `w − Kη`. -/
theorem step_iff_loopShift (S : LinearSystem 𝕜 m n p) {K : Matrix (Fin m) (Fin p) 𝕜}
    (hK : K ∈ admissibleFeedback S.D) (ξ ξ' : EuclideanSpace 𝕜 (Fin n))
    (w : EuclideanSpace 𝕜 (Fin m)) (η : EuclideanSpace 𝕜 (Fin p)) :
    (ξ' = toEuclideanLin S.A ξ + toEuclideanLin S.B w ∧
        η = toEuclideanLin S.C ξ + toEuclideanLin S.D w) ↔
      (ξ' = toEuclideanLin (S.loopShift K).A ξ +
          toEuclideanLin (S.loopShift K).B (w - toEuclideanLin K η) ∧
        η = toEuclideanLin (S.loopShift K).C ξ +
          toEuclideanLin (S.loopShift K).D (w - toEuclideanLin K η)) := by
  have hdet : IsUnit (1 - S.D * K).det := isUnit_iff_ne_zero.mpr (mem_admissibleFeedback.mp hK)
  obtain ⟨v, hv⟩ : ∃ v, v = w - toEuclideanLin K η := ⟨_, rfl⟩
  rw [← hv]
  have hw : w = v + toEuclideanLin K η := by rw [hv, sub_add_cancel]
  -- `I − DK` and its inverse undo each other.
  have hinv : ∀ z, η = toEuclideanLin (1 - S.D * K)⁻¹ z ↔ toEuclideanLin (1 - S.D * K) η = z := by
    intro z
    have h1 : ∀ y, toEuclideanLin (1 - S.D * K) (toEuclideanLin (1 - S.D * K)⁻¹ y) = y :=
      fun y ↦ by
        rw [← LinearMap.comp_apply, ← toLpLin_mul_same, mul_nonsing_inv _ hdet, toLpLin_one,
          LinearMap.id_apply]
    have h2 : ∀ y, toEuclideanLin (1 - S.D * K)⁻¹ (toEuclideanLin (1 - S.D * K) y) = y :=
      fun y ↦ by
        rw [← LinearMap.comp_apply, ← toLpLin_mul_same, nonsing_inv_mul _ hdet, toLpLin_one,
          LinearMap.id_apply]
    constructor
    · rintro rfl
      exact h1 z
    · rintro rfl
      exact (h2 η).symm
  have hM : toEuclideanLin (1 - S.D * K) η = η - toEuclideanLin S.D (toEuclideanLin K η) := by
    rw [map_sub, toLpLin_one, LinearMap.sub_apply, LinearMap.id_apply, toLpLin_mul_same,
      LinearMap.comp_apply]
  -- The output equation, solved for `η` as in the thesis.
  have hout : η = toEuclideanLin S.C ξ + toEuclideanLin S.D w ↔
      η = toEuclideanLin (S.loopShift K).C ξ + toEuclideanLin (S.loopShift K).D v := by
    calc η = toEuclideanLin S.C ξ + toEuclideanLin S.D w
        ↔ η - toEuclideanLin S.D (toEuclideanLin K η) =
            toEuclideanLin S.C ξ + toEuclideanLin S.D v := by
          rw [hw, map_add, ← add_assoc, sub_eq_iff_eq_add]
      _ ↔ toEuclideanLin (1 - S.D * K) η = toEuclideanLin S.C ξ + toEuclideanLin S.D v := by
          rw [hM]
      _ ↔ η = toEuclideanLin (1 - S.D * K)⁻¹ (toEuclideanLin S.C ξ + toEuclideanLin S.D v) :=
          (hinv _).symm
      _ ↔ η = toEuclideanLin (S.loopShift K).C ξ + toEuclideanLin (S.loopShift K).D v := by
          rw [loopShift_C, loopShift_D, toLpLin_mul_same, toLpLin_mul_same, LinearMap.comp_apply,
            LinearMap.comp_apply, map_add]
  -- Given the output equation, the two state equations agree.
  have hstate : η = toEuclideanLin S.C ξ + toEuclideanLin S.D w →
      toEuclideanLin S.A ξ + toEuclideanLin S.B w =
        toEuclideanLin (S.loopShift K).A ξ + toEuclideanLin (S.loopShift K).B v := by
    intro hy
    have hη : toEuclideanLin (1 - S.D * K)⁻¹ (toEuclideanLin S.C ξ) +
        toEuclideanLin (1 - S.D * K)⁻¹ (toEuclideanLin S.D v) = η := by
      have h := hout.mp hy
      simp only [loopShift_C, loopShift_D, toLpLin_mul_same, LinearMap.comp_apply] at h
      exact h.symm
    rw [loopShift_A, loopShift_B]
    simp only [map_add, LinearMap.add_apply, toLpLin_mul_same, LinearMap.comp_apply]
    rw [hw, map_add, ← hη, map_add, map_add]
    abel
  constructor
  · rintro ⟨hx, hy⟩
    exact ⟨hx.trans (hstate hy), hout.mp hy⟩
  · rintro ⟨hx, hy⟩
    have hy' := hout.mpr hy
    exact ⟨hx.trans (hstate hy').symm, hy'⟩

/-- Lemma 3.1.4 (a): for admissible `K`, `(u, x, y)` is a trajectory of `(A, B, C, D)` exactly
when `(u − Ky, x, y)` is a trajectory of `(A_K, B_K, C_K, D_K)`. -/
theorem mem_behaviour_loopShift_iff (S : LinearSystem 𝕜 m n p) {K : Matrix (Fin m) (Fin p) 𝕜}
    (hK : K ∈ admissibleFeedback S.D) (u : ℕ → EuclideanSpace 𝕜 (Fin m))
    (x : ℕ → EuclideanSpace 𝕜 (Fin n)) (y : ℕ → EuclideanSpace 𝕜 (Fin p)) :
    (u, x, y) ∈ S.behaviour ↔
      (fun t ↦ u t - toEuclideanLin K (y t), x, y) ∈ (S.loopShift K).behaviour := by
  simp only [mem_behaviour]
  exact forall_congr' fun t ↦ step_iff_loopShift S hK (x t) (x (t + 1)) (u t) (y t)

/-- Lemma 3.1.4 (c), stabilizability: for admissible `K`, `(A_K, B_K, C_K, D_K)` is stabilizable
exactly when `(A, B, C, D)` is. -/
theorem stabilizable_loopShift_iff (S : LinearSystem 𝕜 m n p) {K : Matrix (Fin m) (Fin p) 𝕜}
    (hK : K ∈ admissibleFeedback S.D) : (S.loopShift K).Stabilizable ↔ S.Stabilizable := by
  have hdet : IsUnit (1 - S.D * K).det := isUnit_iff_ne_zero.mpr (mem_admissibleFeedback.mp hK)
  constructor
  · -- `A_K + B_K F = A + B (K(I − DK)⁻¹C + (I + K(I − DK)⁻¹D) F)`.
    rintro ⟨F, hF⟩
    refine ⟨K * (1 - S.D * K)⁻¹ * S.C + (1 + K * (1 - S.D * K)⁻¹ * S.D) * F, ?_⟩
    have heq : S.A + S.B * (K * (1 - S.D * K)⁻¹ * S.C + (1 + K * (1 - S.D * K)⁻¹ * S.D) * F) =
        (S.loopShift K).A + (S.loopShift K).B * F := by
      simp only [loopShift_A, loopShift_B, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul,
        Matrix.mul_assoc]
      abel
    rw [heq]
    exact hF
  · -- `B_K (I − KD) = B`, so `A_K + B_K (I − KD)(F − K(I − DK)⁻¹C) = A + BF`.
    rintro ⟨F, hF⟩
    have hBK : (S.loopShift K).B * (1 - K * S.D) = S.B := by
      have hL : S.B * K * ((1 - S.D * K)⁻¹ * (1 - S.D * K)) * S.D = S.B * K * S.D := by
        rw [nonsing_inv_mul _ hdet, Matrix.mul_one]
      simp only [loopShift_B, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_assoc] at hL ⊢
      rw [hL]
      abel
    refine ⟨(1 - K * S.D) * (F - K * (1 - S.D * K)⁻¹ * S.C), ?_⟩
    have heq : (S.loopShift K).A +
        (S.loopShift K).B * ((1 - K * S.D) * (F - K * (1 - S.D * K)⁻¹ * S.C)) = S.A + S.B * F := by
      rw [← Matrix.mul_assoc, hBK, loopShift_A]
      simp only [Matrix.mul_sub, Matrix.mul_assoc]
      abel
    rw [heq]
    exact hF

/-- Lemma 3.1.4 (c), detectability: for admissible `K`, `(A_K, B_K, C_K, D_K)` is detectable
exactly when `(A, B, C, D)` is. -/
theorem detectable_loopShift_iff (S : LinearSystem 𝕜 m n p) {K : Matrix (Fin m) (Fin p) 𝕜}
    (hK : K ∈ admissibleFeedback S.D) : (S.loopShift K).Detectable ↔ S.Detectable := by
  have hdet : IsUnit (1 - S.D * K).det := isUnit_iff_ne_zero.mpr (mem_admissibleFeedback.mp hK)
  rw [detectable_iff, detectable_iff]
  constructor
  · -- `A_K + H C_K = A + (BK + H)(I − DK)⁻¹C`.
    rintro ⟨H, hH⟩
    refine ⟨(S.B * K + H) * (1 - S.D * K)⁻¹, ?_⟩
    have heq : S.A + (S.B * K + H) * (1 - S.D * K)⁻¹ * S.C =
        (S.loopShift K).A + H * (S.loopShift K).C := by
      simp only [loopShift_A, loopShift_C, Matrix.add_mul, Matrix.mul_assoc]
      abel
    rw [heq]
    exact hH
  · -- `A_K + (H(I − DK) − BK) C_K = A + HC`.
    rintro ⟨H, hH⟩
    refine ⟨H * (1 - S.D * K) - S.B * K, ?_⟩
    have heq : (S.loopShift K).A + (H * (1 - S.D * K) - S.B * K) * (S.loopShift K).C =
        S.A + H * S.C := by
      rw [loopShift_A, loopShift_C, Matrix.sub_mul, Matrix.mul_assoc H,
        ← Matrix.mul_assoc (1 - S.D * K), mul_nonsing_inv _ hdet, Matrix.one_mul]
      simp only [Matrix.mul_assoc]
      abel
    rw [heq]
    exact hH

/-- Lemma 3.1.4 (c): for admissible `K`, `(A, B, C, D)` is stabilizable and detectable exactly
when `(A_K, B_K, C_K, D_K)` is. -/
theorem stabilizable_and_detectable_loopShift_iff (S : LinearSystem 𝕜 m n p)
    {K : Matrix (Fin m) (Fin p) 𝕜} (hK : K ∈ admissibleFeedback S.D) :
    S.Stabilizable ∧ S.Detectable ↔
      (S.loopShift K).Stabilizable ∧ (S.loopShift K).Detectable := by
  rw [stabilizable_loopShift_iff S hK, detectable_loopShift_iff S hK]

end LinearSystem

end LureStability
