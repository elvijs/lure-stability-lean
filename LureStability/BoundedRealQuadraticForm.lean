module

public import LureStability.BoundedReal
public import LureStability.Certificate
public import LureStability.QuadraticForm

/-!
# Quadratic forms from the bounded real lemma

Lemma 2.2.5 (p. 22) and Lemma 3.2.8 (p. 36), from the named hypothesis `BoundedRealLemma`.

The proof of Lemma 2.2.5 applies the bounded real lemma to `(A, ρB, C, ρD)` with
`ρ := ‖G‖_H∞⁻¹`. This gives a positive semi-definite `P` such that `V(ξ) := ⟨Pξ, ξ⟩` satisfies
`V(x(t + 1)) − V(x(t)) ≤ ‖u(t)‖² − ρ²‖y(t)‖²` along every trajectory. The argument uses only
`‖G‖_H∞ ≤ 1/ρ` and `‖G(z₀)‖ < 1/ρ` for some `|z₀| = 1`
(`BoundedRealLemma.exists_storage_of_le`). Lean scales the output instead of the input: the
transfer function of `(A, B, ρC, ρD)` is also `ρG`, and its dissipation inequality is the one
wanted, with no change of variables.

Finding F14: the proof of Lemma 3.2.8 applies Lemma 2.2.5 to the loop-shifted system, which needs
`‖G^K(z₀)‖ < ‖G^K‖_H∞`. The hypotheses give only `‖G^K(z₀)‖ < 1/r` and `‖G^K‖_H∞ ≤ 1/r`. When
`‖G^K‖_H∞ < 1/r` and `G^K` is constant, Lemma 2.2.5 does not apply. The general form above, with
`ρ := r`, gives Lemma 3.2.8 in all cases (`BoundedRealLemma.certificate`).

In both lemmas `ker P ⊆ ker C` follows from the dissipation inequality with `u = 0`: if `Pξ = 0`
then `0 ≤ V(Aξ) ≤ −ρ²‖Cξ‖²`, so `Cξ = 0`. The thesis argues the same way from the first bounded
real equation.
-/

@[expose] public section

open Matrix RCLike
open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator ENNReal

namespace LureStability

variable {𝕜 : Type*} [RCLike 𝕜] {m n p : ℕ}

/-- `toComplex` maps a real number to itself. -/
theorem toComplex_ofReal (x : ℝ) : toComplex 𝕜 (x : 𝕜) = x := by
  simp

/-- Complexification commutes with `I − DK`. -/
theorem map_toComplex_one_sub_mul (D : Matrix (Fin p) (Fin m) 𝕜)
    (K : Matrix (Fin m) (Fin p) 𝕜) :
    (1 - D * K).map (toComplex 𝕜) = 1 - D.map (toComplex 𝕜) * K.map (toComplex 𝕜) := by
  rw [Matrix.map_sub _ (map_sub (toComplex 𝕜)),
    Matrix.map_one (toComplex 𝕜) (map_zero _) (map_one _), Matrix.map_mul]

/-- A feedback that is admissible over `ℂ` is admissible over `𝕜`. -/
theorem mem_admissibleFeedback_of_map {D : Matrix (Fin p) (Fin m) 𝕜}
    {K : Matrix (Fin m) (Fin p) 𝕜}
    (h : K.map (toComplex 𝕜) ∈ admissibleFeedback (D.map (toComplex 𝕜))) :
    K ∈ admissibleFeedback D := by
  rw [mem_admissibleFeedback] at h ⊢
  rw [← map_toComplex_one_sub_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at h
  exact fun h0 ↦ h (by rw [h0, map_zero])

namespace LinearSystem

/-- `(A, B, ρC, ρD)`: the system with its output scaled by `ρ`. Its transfer function is
`ρG`. -/
@[simps]
def scaleOutput (S : LinearSystem 𝕜 m n p) (ρ : 𝕜) : LinearSystem 𝕜 m n p where
  A := S.A
  B := S.B
  C := ρ • S.C
  D := ρ • S.D

theorem complexify_scaleOutput (S : LinearSystem 𝕜 m n p) (ρ : 𝕜) :
    (S.scaleOutput ρ).complexify = S.complexify.scaleOutput (toComplex 𝕜 ρ) := by
  have hC : (S.scaleOutput ρ).complexify.C = (S.complexify.scaleOutput (toComplex 𝕜 ρ)).C := by
    change (ρ • S.C).map (toComplex 𝕜) = toComplex 𝕜 ρ • S.C.map (toComplex 𝕜)
    exact Matrix.map_smul' _ ρ S.C (map_mul (toComplex 𝕜))
  have hD : (S.scaleOutput ρ).complexify.D = (S.complexify.scaleOutput (toComplex 𝕜 ρ)).D := by
    change (ρ • S.D).map (toComplex 𝕜) = toComplex 𝕜 ρ • S.D.map (toComplex 𝕜)
    exact Matrix.map_smul' _ ρ S.D (map_mul (toComplex 𝕜))
  refine ext_of_step fun _ _ _ _ h ↦ ?_
  rwa [← hC, ← hD]

theorem transferFunction_scaleOutput (T : LinearSystem ℂ m n p) (c z : ℂ) :
    (T.scaleOutput c).transferFunction z = c • T.transferFunction z := by
  simp only [transferFunction, scaleOutput_A, scaleOutput_B, scaleOutput_C, scaleOutput_D,
    Matrix.smul_mul, smul_add]

theorem Stabilizable.scaleOutput {S : LinearSystem 𝕜 m n p} (h : S.Stabilizable) (ρ : 𝕜) :
    (S.scaleOutput ρ).Stabilizable :=
  h

theorem Detectable.scaleOutput {S : LinearSystem 𝕜 m n p} (h : S.Detectable) {ρ : 𝕜}
    (hρ : ρ ≠ 0) : (S.scaleOutput ρ).Detectable := by
  obtain ⟨H, hH⟩ := detectable_iff.mp h
  refine detectable_iff.mpr ⟨ρ⁻¹ • H, ?_⟩
  rwa [scaleOutput_A, scaleOutput_C, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    inv_mul_cancel₀ hρ, one_smul]

/-- `ker C_K ⊆ ker C` for admissible `K`, as `C = (I − DK) C_K`. -/
theorem ker_loopShift_C_le (S : LinearSystem 𝕜 m n p) {K : Matrix (Fin m) (Fin p) 𝕜}
    (hK : K ∈ admissibleFeedback S.D) :
    LinearMap.ker (toEuclideanLin (S.loopShift K).C) ≤ LinearMap.ker (toEuclideanLin S.C) := by
  have hdet : IsUnit (1 - S.D * K).det := isUnit_iff_ne_zero.mpr (mem_admissibleFeedback.mp hK)
  intro ξ hξ
  rw [LinearMap.mem_ker] at hξ ⊢
  have h := congrArg (toEuclideanLin (1 - S.D * K)) hξ
  rwa [loopShift_C, ← LinearMap.comp_apply, ← toLpLin_mul_same, ← Matrix.mul_assoc,
    mul_nonsing_inv _ hdet, Matrix.one_mul, map_zero] at h

/-- Loop shifting commutes with complexification. -/
theorem complexify_loopShift (S : LinearSystem 𝕜 m n p) {K : Matrix (Fin m) (Fin p) 𝕜}
    (hK : K ∈ admissibleFeedback S.D) :
    (S.loopShift K).complexify = S.complexify.loopShift (K.map (toComplex 𝕜)) := by
  have hdet : IsUnit (1 - S.D * K).det := isUnit_iff_ne_zero.mpr (mem_admissibleFeedback.mp hK)
  have hinv : ((1 - S.D * K)⁻¹).map (toComplex 𝕜) =
      (1 - S.D.map (toComplex 𝕜) * K.map (toComplex 𝕜))⁻¹ := by
    rw [← map_toComplex_one_sub_mul]
    refine (Matrix.inv_eq_right_inv ?_).symm
    rw [← Matrix.map_mul, mul_nonsing_inv _ hdet,
      Matrix.map_one (toComplex 𝕜) (map_zero _) (map_one _)]
  have hA : (S.loopShift K).complexify.A = (S.complexify.loopShift (K.map (toComplex 𝕜))).A := by
    change (S.A + S.B * K * (1 - S.D * K)⁻¹ * S.C).map (toComplex 𝕜) =
      S.A.map (toComplex 𝕜) + S.B.map (toComplex 𝕜) * K.map (toComplex 𝕜) *
        (1 - S.D.map (toComplex 𝕜) * K.map (toComplex 𝕜))⁻¹ * S.C.map (toComplex 𝕜)
    rw [Matrix.map_add _ (map_add (toComplex 𝕜)), Matrix.map_mul, Matrix.map_mul,
      Matrix.map_mul, hinv]
  have hB : (S.loopShift K).complexify.B = (S.complexify.loopShift (K.map (toComplex 𝕜))).B := by
    change (S.B + S.B * K * (1 - S.D * K)⁻¹ * S.D).map (toComplex 𝕜) =
      S.B.map (toComplex 𝕜) + S.B.map (toComplex 𝕜) * K.map (toComplex 𝕜) *
        (1 - S.D.map (toComplex 𝕜) * K.map (toComplex 𝕜))⁻¹ * S.D.map (toComplex 𝕜)
    rw [Matrix.map_add _ (map_add (toComplex 𝕜)), Matrix.map_mul, Matrix.map_mul,
      Matrix.map_mul, hinv]
  have hC : (S.loopShift K).complexify.C = (S.complexify.loopShift (K.map (toComplex 𝕜))).C := by
    change ((1 - S.D * K)⁻¹ * S.C).map (toComplex 𝕜) =
      (1 - S.D.map (toComplex 𝕜) * K.map (toComplex 𝕜))⁻¹ * S.C.map (toComplex 𝕜)
    rw [Matrix.map_mul, hinv]
  have hD : (S.loopShift K).complexify.D = (S.complexify.loopShift (K.map (toComplex 𝕜))).D := by
    change ((1 - S.D * K)⁻¹ * S.D).map (toComplex 𝕜) =
      (1 - S.D.map (toComplex 𝕜) * K.map (toComplex 𝕜))⁻¹ * S.D.map (toComplex 𝕜)
    rw [Matrix.map_mul, hinv]
  refine ext_of_step fun _ _ _ _ h ↦ ?_
  rwa [← hA, ← hB, ← hC, ← hD]

/-- For `ρ ≥ 0`, the transfer function `ρG` of `(A, B, ρC, ρD)` has norm `ρ‖G(z)‖` at every `z`. -/
theorem norm_transferFunction_scaleOutput (S : LinearSystem 𝕜 m n p) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (z : ℂ) : ‖(S.scaleOutput (ρ : 𝕜)).complexify.transferFunction z‖ =
      ρ * ‖S.complexify.transferFunction z‖ := by
  rw [S.complexify_scaleOutput, transferFunction_scaleOutput, toComplex_ofReal, norm_smul,
    Complex.norm_real, Real.norm_of_nonneg hρ]

/-- If `‖G‖_H∞ ≤ 1/ρ`, the transfer function `ρG` of `(A, B, ρC, ρD)` has `‖ρG‖_H∞ ≤ 1`. -/
theorem hInfNorm_scaleOutput_le_one (S : LinearSystem 𝕜 m n p) {ρ : ℝ} (hρ : 0 < ρ)
    (hG : hInfNorm S.complexify.transferFunction ≤ ENNReal.ofReal (1 / ρ)) :
    hInfNorm (S.scaleOutput (ρ : 𝕜)).complexify.transferFunction ≤ 1 := by
  have hle := (hInfNorm_le_ofReal_iff (one_div_pos.mpr hρ).le).mp hG
  rw [← ENNReal.ofReal_one, hInfNorm_le_ofReal_iff zero_le_one]
  intro z hz
  rw [S.norm_transferFunction_scaleOutput hρ.le]
  calc ρ * ‖S.complexify.transferFunction z‖ ≤ ρ * (1 / ρ) :=
        mul_le_mul_of_nonneg_left (hle z hz) hρ.le
    _ = 1 := mul_one_div_cancel hρ.ne'

/-- A storage function of `(A, B, ρC, ρD)` for the supply rate `‖u‖² − ‖y‖²` is one of
`(A, B, C, D)` for `‖u‖² − ρ²‖y‖²`. If it is positive semi-definite, its kernel lies in `ker C`:
if `Pξ = 0`, the inequality with `u = 0` gives `0 ≤ V(Aξ) ≤ −ρ²‖Cξ‖²`. -/
theorem IsDissipative.of_scaleOutput {S : LinearSystem 𝕜 m n p} {ρ : ℝ} (hρ : 0 < ρ)
    {P : Matrix (Fin n) (Fin n) 𝕜} (hP : P.PosSemidef)
    (h : (S.scaleOutput (ρ : 𝕜)).IsDissipative P) :
    LinearMap.ker (toEuclideanLin P) ≤ LinearMap.ker (toEuclideanLin S.C) ∧
      ∀ ξ u, re ⟪toEuclideanLin S.A ξ + toEuclideanLin S.B u,
          toEuclideanLin P (toEuclideanLin S.A ξ + toEuclideanLin S.B u)⟫_𝕜 -
        re ⟪ξ, toEuclideanLin P ξ⟫_𝕜 ≤
          ‖u‖ ^ 2 - ρ ^ 2 * ‖toEuclideanLin S.C ξ + toEuclideanLin S.D u‖ ^ 2 := by
  have key : ∀ ξ u, re ⟪toEuclideanLin S.A ξ + toEuclideanLin S.B u,
        toEuclideanLin P (toEuclideanLin S.A ξ + toEuclideanLin S.B u)⟫_𝕜 -
      re ⟪ξ, toEuclideanLin P ξ⟫_𝕜 ≤
        ‖u‖ ^ 2 - ρ ^ 2 * ‖toEuclideanLin S.C ξ + toEuclideanLin S.D u‖ ^ 2 := by
    intro ξ u
    have h' := h ξ u
    rw [scaleOutput_C, scaleOutput_D, map_smul, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, ← smul_add, norm_smul, mul_pow, norm_ofReal, abs_of_pos hρ] at h'
    exact h'
  refine ⟨fun ξ hξ ↦ ?_, key⟩
  rw [LinearMap.mem_ker] at hξ ⊢
  have h' := key ξ 0
  have hV := (isPositive_toEuclideanLin_iff.mpr hP).re_inner_nonneg_right (toEuclideanLin S.A ξ)
  rw [map_zero, add_zero, map_zero, add_zero, hξ, inner_zero_right, map_zero, norm_zero] at h'
  have hsq : ‖toEuclideanLin S.C ξ‖ ^ 2 ≤ 0 := by nlinarith [pow_pos hρ 2]
  exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp (le_antisymm hsq (sq_nonneg _)))

end LinearSystem

/-- Lemma 2.2.5 for any `ρ > 0` with `‖G‖_H∞ ≤ 1/ρ` and `‖G(z₀)‖ < 1/ρ` for some `|z₀| = 1`
(Finding F14): some positive semi-definite `P` with `ker P ⊆ ker C` satisfies
`⟨P(Aξ + Bu), Aξ + Bu⟩ − ⟨Pξ, ξ⟩ ≤ ‖u‖² − ρ²‖Cξ + Du‖²` for all `ξ` and `u`. -/
theorem BoundedRealLemma.exists_storage_of_le (hBRL : BoundedRealLemma)
    (S : LinearSystem 𝕜 m n p) (hS : S.Stabilizable) (hD : S.Detectable) {ρ : ℝ} (hρ : 0 < ρ)
    (hG : hInfNorm S.complexify.transferFunction ≤ ENNReal.ofReal (1 / ρ))
    (hz₀ : ∃ z₀ : ℂ, ‖z₀‖ = 1 ∧ ‖S.complexify.transferFunction z₀‖ < 1 / ρ) :
    ∃ P : Matrix (Fin n) (Fin n) 𝕜, P.PosSemidef ∧
      LinearMap.ker (toEuclideanLin P) ≤ LinearMap.ker (toEuclideanLin S.C) ∧
      ∀ ξ u, re ⟪toEuclideanLin S.A ξ + toEuclideanLin S.B u,
          toEuclideanLin P (toEuclideanLin S.A ξ + toEuclideanLin S.B u)⟫_𝕜 -
        re ⟪ξ, toEuclideanLin P ξ⟫_𝕜 ≤
          ‖u‖ ^ 2 - ρ ^ 2 * ‖toEuclideanLin S.C ξ + toEuclideanLin S.D u‖ ^ 2 := by
  obtain ⟨z₀, hz₀1, hz₀G⟩ := hz₀
  have hTz₀ : ‖(S.scaleOutput (ρ : 𝕜)).complexify.transferFunction z₀‖ < 1 := by
    rw [S.norm_transferFunction_scaleOutput hρ.le]
    calc ρ * ‖S.complexify.transferFunction z₀‖ < ρ * (1 / ρ) := mul_lt_mul_of_pos_left hz₀G hρ
      _ = 1 := mul_one_div_cancel hρ.ne'
  obtain ⟨P, hP, hdiss⟩ := hBRL.exists_posSemidef_isDissipative (S.scaleOutput (ρ : 𝕜))
    (hS.scaleOutput _) (hD.scaleOutput (RCLike.ofReal_ne_zero.mpr hρ.ne'))
    (S.hInfNorm_scaleOutput_le_one hρ hG) ⟨z₀, hz₀1, hTz₀⟩
  exact ⟨P, hP, hdiss.of_scaleOutput hρ hP⟩

/-- Lemma 2.2.5: if `‖G‖_H∞ < ∞` and `‖G(z₀)‖ < ‖G‖_H∞` for some `|z₀| = 1`, some positive
semi-definite `P` makes `V(ξ) := ⟨Pξ, ξ⟩` satisfy
`V(x(t + 1)) − V(x(t)) ≤ ‖u(t)‖² − ‖G‖_H∞⁻² ‖y(t)‖²` along every trajectory `(u, x, y)`, and some
projection `Π` with `ker Π ⊆ ker C` and some `c > 0` give `V(ξ) ≥ c ‖Πξ‖²` for all `ξ`. -/
theorem BoundedRealLemma.exists_storage (hBRL : BoundedRealLemma) (S : LinearSystem 𝕜 m n p)
    (hS : S.Stabilizable) (hD : S.Detectable) (hG : hInfNorm S.complexify.transferFunction ≠ ⊤)
    (hz₀ : ∃ z₀ : ℂ, ‖z₀‖ = 1 ∧
      ‖S.complexify.transferFunction z₀‖ < (hInfNorm S.complexify.transferFunction).toReal) :
    ∃ P : Matrix (Fin n) (Fin n) 𝕜, P.PosSemidef ∧
      (∀ u x y, (u, x, y) ∈ S.behaviour → ∀ t,
        re ⟪x (t + 1), toEuclideanLin P (x (t + 1))⟫_𝕜 - re ⟪x t, toEuclideanLin P (x t)⟫_𝕜 ≤
          ‖u t‖ ^ 2 - (hInfNorm S.complexify.transferFunction).toReal⁻¹ ^ 2 * ‖y t‖ ^ 2) ∧
      ∃ Pr : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n), IsIdempotentElem Pr ∧
        LinearMap.ker Pr ≤ LinearMap.ker (toEuclideanLin S.C) ∧
        ∃ c > 0, ∀ ξ, c * ‖Pr ξ‖ ^ 2 ≤ re ⟪ξ, toEuclideanLin P ξ⟫_𝕜 := by
  obtain ⟨z₀, hz₀1, hz₀G⟩ := hz₀
  have hγ : 0 < (hInfNorm S.complexify.transferFunction).toReal :=
    (norm_nonneg _).trans_lt hz₀G
  obtain ⟨P, hP, hker, hdiss⟩ := hBRL.exists_storage_of_le S hS hD (inv_pos.mpr hγ)
    (by rw [one_div, inv_inv, ENNReal.ofReal_toReal hG]) ⟨z₀, hz₀1, by rwa [one_div, inv_inv]⟩
  obtain ⟨Pr, hPr, hkerPr, c, hc, hV⟩ := exists_projection_of_posSemidef hP
  refine ⟨P, hP, fun u x y h t ↦ ?_, Pr, hPr, hkerPr.le.trans hker, c, hc, hV⟩
  obtain ⟨hx, hy⟩ := LinearSystem.mem_behaviour.mp h t
  rw [hx, hy]
  exact hdiss (x t) (u t)

/-- Lemma 3.2.8: if `B_C(K, r) ⊆ S_C(G)` and `‖G^K(z₀)‖ < 1/r` for some `|z₀| = 1`, then
`(A, B, C, D)`, `K` and `r` have a certificate. That is, `K` is admissible, `A_K` is Schur
stable, and some positive semi-definite `P` with `ker P ⊆ ker C` makes `V(ξ) := ⟨Pξ, ξ⟩` satisfy
`V(x(t + 1)) − V(x(t)) ≤ ‖u(t) − Ky(t)‖² − r²‖y(t)‖²` along every trajectory `(u, x, y)`. -/
theorem BoundedRealLemma.certificate (hBRL : BoundedRealLemma) (S : LinearSystem 𝕜 m n p)
    (hS : S.Stabilizable) (hD : S.Detectable) (K : Matrix (Fin m) (Fin p) 𝕜) {r : ℝ}
    (hr : 0 < r) (hball : Metric.ball (K.map (toComplex 𝕜)) r ⊆ S.stabilizingFeedback)
    (hz₀ : ∃ z₀ : ℂ, ‖z₀‖ = 1 ∧
      ‖(S.complexify.loopShift (K.map (toComplex 𝕜))).transferFunction z₀‖ < 1 / r) :
    S.Certificate K r := by
  obtain ⟨hKc, hG⟩ := (S.ball_subset_stabilizingFeedback_iff_hInfNorm_le _ hr).mp hball
  obtain ⟨hKadm, hKstab⟩ := LinearSystem.mem_stabilizingFeedback.mp hKc
  have hK : K ∈ admissibleFeedback S.D := mem_admissibleFeedback_of_map hKadm
  have hT := S.complexify_loopShift hK
  obtain ⟨hTS, hTD⟩ := (S.stabilizable_and_detectable_loopShift_iff hK).mp ⟨hS, hD⟩
  rw [← hT] at hG hz₀ hKstab
  obtain ⟨P, hP, hker, hdiss⟩ := hBRL.exists_storage_of_le (S.loopShift K) hTS hTD hr hG hz₀
  refine ⟨hK, schurStable_map_toComplex.mp hKstab, P, hP,
    hker.trans (S.ker_loopShift_C_le hK), fun u x y h t ↦ ?_⟩
  obtain ⟨hx, hy⟩ :=
    LinearSystem.mem_behaviour.mp ((S.mem_behaviour_loopShift_iff hK u x y).mp h) t
  have h1 := hdiss (x t) (u t - toEuclideanLin K (y t))
  rw [← hx, ← hy] at h1
  exact h1

end LureStability
