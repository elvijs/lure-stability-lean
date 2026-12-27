module

public import LureStability.BoundedRealMinimal
public import LureStability.MainResults

/-!
# Lemmas 2.2.6 and 3.2.9 and Propositions 4.2.9 and 5.3.5: controllable and observable systems

The versions of Lemmas 2.2.5 and 3.2.8, Proposition 4.2.1 and Theorem 5.3.1 for controllable and
observable systems.
They come from Lemma 2.2.4 (`BoundedRealLemma.exists_posSemidef_isDissipative_of_minimal`) and
need no point `|z₀| = 1` at which `‖G(z₀)‖` is below the bound.

* Lemma 2.2.6 (`BoundedRealLemma.exists_storage_of_minimal`). Finding F15: the thesis assumes a
  controllable and detectable system, but its proof uses Lemma 2.2.4, which needs a controllable
  and observable one, and its only use, in Lemma 3.2.9, has an observable system. So it is stated
  here for controllable and observable systems. As for Lemma 2.2.5, a general form with any
  `ρ > 0` and `‖G‖_H∞ ≤ 1/ρ` comes first (`BoundedRealLemma.exists_storage_of_minimal_of_le`):
  Lemma 2.2.4 applies to `(A, B, ρC, ρD)`, which is controllable and observable and has transfer
  function `ρG`.
* Lemma 3.2.9 (`BoundedRealLemma.exists_posDef_storage_of_minimal`). As for Lemma 3.2.8, the
  general form of Lemma 2.2.6 applies to the loop-shifted system with `ρ := r`, and the
  loop-shifted system is controllable and observable. If `Pξ = 0`, the inequality with input `0`
  gives `0 ≤ V(A_K ξ) ≤ −r²‖C_K ξ‖² ≤ 0`, so `ker P` is invariant under `A_K` and lies in
  `ker C_K`. Observability then makes `P` positive definite, and the projection of the thesis's
  statement is the identity. `BoundedRealLemma.certificate_of_minimal` records the certificate.
* Proposition 4.2.9 (`BoundedRealLemma.isGloballyStable_of_minimal`,
  `BoundedRealLemma.isGloballyAsymptoticallyStable_of_minimal` and
  `BoundedRealLemma.isGloballyExponentiallyStable_of_minimal`): Proposition 4.2.1 from the
  certificate of Lemma 3.2.9. Part (b) assumes `p ≥ 1`, as Proposition 4.2.1 (b) does. The proof
  of part (c) uses detectability, which the certificate provides, as for Proposition 5.3.5 below.
* Proposition 5.3.5 (`BoundedRealLemma.isISS_of_minimal`). Finding F2: the thesis assumes a
  stabilizable and detectable system, but its proof uses Lemma 3.2.9. So it is stated here for
  controllable and observable systems. The proof of Theorem 5.3.1 also uses detectability, which
  the ball condition provides: `A_K = A + (BK(I − DK)⁻¹)C` is Schur stable.
-/

@[expose] public section

open Matrix RCLike
open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator ENNReal NNReal

namespace LureStability

variable {𝕜 : Type*} [RCLike 𝕜] {m n p : ℕ}

/-- Lemma 2.2.6 with a given gain: for a controllable and observable system and `ρ > 0` with
`‖G‖_H∞ ≤ 1/ρ`, some positive semi-definite `P` with `ker P ⊆ ker C` satisfies
`⟨P(Aξ + Bu), Aξ + Bu⟩ − ⟨Pξ, ξ⟩ ≤ ‖u‖² − ρ²‖Cξ + Du‖²` for all `ξ` and `u`. -/
theorem BoundedRealLemma.exists_storage_of_minimal_of_le (hBRL : BoundedRealLemma)
    (S : LinearSystem 𝕜 m n p) (hC : S.Controllable) (hO : S.Observable) {ρ : ℝ} (hρ : 0 < ρ)
    (hG : hInfNorm S.complexify.transferFunction ≤ ENNReal.ofReal (1 / ρ)) :
    ∃ P : Matrix (Fin n) (Fin n) 𝕜, P.PosSemidef ∧
      LinearMap.ker (toEuclideanLin P) ≤ LinearMap.ker (toEuclideanLin S.C) ∧
      ∀ ξ u, re ⟪toEuclideanLin S.A ξ + toEuclideanLin S.B u,
          toEuclideanLin P (toEuclideanLin S.A ξ + toEuclideanLin S.B u)⟫_𝕜 -
        re ⟪ξ, toEuclideanLin P ξ⟫_𝕜 ≤
          ‖u‖ ^ 2 - ρ ^ 2 * ‖toEuclideanLin S.C ξ + toEuclideanLin S.D u‖ ^ 2 := by
  obtain ⟨P, hP, hdiss⟩ := hBRL.exists_posSemidef_isDissipative_of_minimal
    (S.scaleOutput (ρ : 𝕜)) (hC.scaleOutput _)
    (hO.scaleOutput (RCLike.ofReal_ne_zero.mpr hρ.ne')) (S.hInfNorm_scaleOutput_le_one hρ hG)
  exact ⟨P, hP, hdiss.of_scaleOutput hρ hP⟩

/-- Lemma 2.2.6, for controllable and observable systems (Finding F15): if `‖G‖_H∞ < ∞`, some
positive semi-definite `P` makes `V(ξ) := ⟨Pξ, ξ⟩` satisfy
`V(x(t + 1)) − V(x(t)) ≤ ‖u(t)‖² − ‖G‖_H∞⁻² ‖y(t)‖²` along every trajectory `(u, x, y)`, and some
projection `Π` with `ker Π ⊆ ker C` and some `c > 0` give `V(ξ) ≥ c ‖Πξ‖²` for all `ξ`. For
`G = 0` the thesis's `‖G‖_H∞⁻²` is undefined; in Lean it is `0`, and the estimate still holds. -/
theorem BoundedRealLemma.exists_storage_of_minimal (hBRL : BoundedRealLemma)
    (S : LinearSystem 𝕜 m n p) (hC : S.Controllable) (hO : S.Observable)
    (hG : hInfNorm S.complexify.transferFunction ≠ ⊤) :
    ∃ P : Matrix (Fin n) (Fin n) 𝕜, P.PosSemidef ∧
      (∀ u x y, (u, x, y) ∈ S.behaviour → ∀ t,
        re ⟪x (t + 1), toEuclideanLin P (x (t + 1))⟫_𝕜 - re ⟪x t, toEuclideanLin P (x t)⟫_𝕜 ≤
          ‖u t‖ ^ 2 - (hInfNorm S.complexify.transferFunction).toReal⁻¹ ^ 2 * ‖y t‖ ^ 2) ∧
      ∃ Pr : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n), IsIdempotentElem Pr ∧
        LinearMap.ker Pr ≤ LinearMap.ker (toEuclideanLin S.C) ∧
        ∃ c > 0, ∀ ξ, c * ‖Pr ξ‖ ^ 2 ≤ re ⟪ξ, toEuclideanLin P ξ⟫_𝕜 := by
  -- A gain `ρ > 0` with `‖G‖_H∞ ≤ 1/ρ` and `‖G‖_H∞⁻² ≤ ρ²`: `ρ := ‖G‖_H∞⁻¹`, or `ρ := 1` if
  -- `G = 0`.
  obtain ⟨ρ, hρ, hGρ, hcoef⟩ : ∃ ρ : ℝ, 0 < ρ ∧
      hInfNorm S.complexify.transferFunction ≤ ENNReal.ofReal (1 / ρ) ∧
      (hInfNorm S.complexify.transferFunction).toReal⁻¹ ^ 2 ≤ ρ ^ 2 := by
    have hγ : 0 ≤ (hInfNorm S.complexify.transferFunction).toReal := ENNReal.toReal_nonneg
    rcases hγ.eq_or_lt with h0 | hpos
    · have hzero : hInfNorm S.complexify.transferFunction = 0 :=
        ((ENNReal.toReal_eq_zero_iff _).mp h0.symm).resolve_right hG
      refine ⟨1, one_pos, by rw [hzero]; exact zero_le, ?_⟩
      rw [← h0, _root_.inv_zero]
      norm_num
    · exact ⟨_, inv_pos.mpr hpos, by rw [one_div, inv_inv, ENNReal.ofReal_toReal hG], le_rfl⟩
  obtain ⟨P, hP, hker, hdiss⟩ := hBRL.exists_storage_of_minimal_of_le S hC hO hρ hGρ
  obtain ⟨Pr, hPr, hkerPr, c, hc, hV⟩ := exists_projection_of_posSemidef hP
  refine ⟨P, hP, fun u x y h t ↦ ?_, Pr, hPr, hkerPr.le.trans hker, c, hc, hV⟩
  obtain ⟨hx, hy⟩ := LinearSystem.mem_behaviour.mp h t
  rw [hx, hy]
  linarith [hdiss (x t) (u t), mul_le_mul_of_nonneg_right hcoef
    (sq_nonneg ‖toEuclideanLin S.C (x t) + toEuclideanLin S.D (u t)‖)]

/-- Lemma 3.2.9: for a controllable and observable system with `B_C(K, r) ⊆ S_C(G)`, some positive
definite `P` makes `V(ξ) := ⟨Pξ, ξ⟩` satisfy `V(x(t + 1)) − V(x(t)) ≤ ‖u(t) − Ky(t)‖² − r²‖y(t)‖²`
along every trajectory `(u, x, y)`. As `P` is positive definite, the projection `Π` of the thesis's
statement can be the identity. -/
theorem BoundedRealLemma.exists_posDef_storage_of_minimal (hBRL : BoundedRealLemma)
    (S : LinearSystem 𝕜 m n p) (hC : S.Controllable) (hO : S.Observable)
    (K : Matrix (Fin m) (Fin p) 𝕜) {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball (K.map (toComplex 𝕜)) r ⊆ S.stabilizingFeedback) :
    ∃ P : Matrix (Fin n) (Fin n) 𝕜, P.PosDef ∧
      ∀ u x y, (u, x, y) ∈ S.behaviour → ∀ t,
        re ⟪x (t + 1), toEuclideanLin P (x (t + 1))⟫_𝕜 - re ⟪x t, toEuclideanLin P (x t)⟫_𝕜 ≤
          ‖u t - toEuclideanLin K (y t)‖ ^ 2 - r ^ 2 * ‖y t‖ ^ 2 := by
  obtain ⟨hKc, hG⟩ := (S.ball_subset_stabilizingFeedback_iff_hInfNorm_le _ hr).mp hball
  obtain ⟨hKadm, -⟩ := LinearSystem.mem_stabilizingFeedback.mp hKc
  have hK : K ∈ admissibleFeedback S.D := mem_admissibleFeedback_of_map hKadm
  rw [← S.complexify_loopShift hK] at hG
  obtain ⟨P, hP, hker, hdiss⟩ := hBRL.exists_storage_of_minimal_of_le (S.loopShift K)
    (hC.loopShift hK) (hO.loopShift hK) hr hG
  -- `ker P` is invariant under `A_K`: if `Pξ = 0`, then `0 ≤ V(A_K ξ) ≤ −r²‖C_K ξ‖² ≤ 0`.
  have hinv : ∀ ξ, toEuclideanLin P ξ = 0 →
      toEuclideanLin P (toEuclideanLin (S.loopShift K).A ξ) = 0 := fun ξ hξ ↦ by
    have h := hdiss ξ 0
    rw [map_zero, add_zero, map_zero, add_zero, hξ, inner_zero_right, map_zero, sub_zero,
      norm_zero] at h
    have hV := (isPositive_toEuclideanLin_iff.mpr hP).re_inner_nonneg_right
      (toEuclideanLin (S.loopShift K).A ξ)
    refine (re_inner_eq_zero_iff_of_posSemidef hP).mp (le_antisymm ?_ hV)
    linarith [mul_nonneg (sq_nonneg r) (sq_nonneg ‖toEuclideanLin (S.loopShift K).C ξ‖)]
  have hpow : ∀ k : ℕ, ∀ ξ, toEuclideanLin P ξ = 0 →
      toEuclideanLin P (toEuclideanLin ((S.loopShift K).A ^ k) ξ) = 0 := by
    intro k
    induction k with
    | zero =>
      intro ξ hξ
      rw [pow_zero, toLpLin_one, LinearMap.id_apply]
      exact hξ
    | succ k ih =>
      intro ξ hξ
      rw [pow_succ', toLpLin_mul_same, LinearMap.comp_apply]
      exact hinv _ (ih ξ hξ)
  -- Hence `ker P ⊆ ker (C_K A_Kᵏ)` for every `k`, and observability makes `P` invertible.
  have hPd : P.PosDef := by
    refine hP.posDef_iff_isUnit.mpr ((isUnit_iff_isUnit_det P).mpr
      (isUnit_iff_ne_zero.mpr fun h0 ↦ ?_))
    obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.mpr h0
    have hξ : toEuclideanLin P (WithLp.toLp 2 v) = 0 := by
      rw [toLpLin_apply, WithLp.ofLp_toLp, hv, WithLp.toLp_zero]
    refine hv0 (LinearSystem.observable_iff.mp (hO.loopShift hK) v fun k ↦ ?_)
    have h1 := LinearMap.mem_ker.mp (hker (LinearMap.mem_ker.mpr (hpow k _ hξ)))
    rw [toLpLin_apply, toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp, mulVec_mulVec] at h1
    exact congrArg WithLp.ofLp h1
  refine ⟨P, hPd, fun u x y h t ↦ ?_⟩
  obtain ⟨hx, hy⟩ :=
    LinearSystem.mem_behaviour.mp ((S.mem_behaviour_loopShift_iff hK u x y).mp h) t
  have h1 := hdiss (x t) (u t - toEuclideanLin K (y t))
  rw [← hx, ← hy] at h1
  exact h1

/-- Lemma 3.2.9 as a certificate: for a controllable and observable system with
`B_C(K, r) ⊆ S_C(G)`, the system `(A, B, C, D)`, `K` and `r` have a certificate. Unlike
Lemma 3.2.8, no point `|z₀| = 1` with `‖G^K(z₀)‖ < 1/r` is needed. -/
theorem BoundedRealLemma.certificate_of_minimal (hBRL : BoundedRealLemma)
    (S : LinearSystem 𝕜 m n p) (hC : S.Controllable) (hO : S.Observable)
    (K : Matrix (Fin m) (Fin p) 𝕜) {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball (K.map (toComplex 𝕜)) r ⊆ S.stabilizingFeedback) :
    S.Certificate K r := by
  obtain ⟨hKc, -⟩ := (S.ball_subset_stabilizingFeedback_iff_hInfNorm_le _ hr).mp hball
  obtain ⟨hKadm, hKstab⟩ := LinearSystem.mem_stabilizingFeedback.mp hKc
  have hK : K ∈ admissibleFeedback S.D := mem_admissibleFeedback_of_map hKadm
  rw [← S.complexify_loopShift hK] at hKstab
  obtain ⟨P, hPd, hdiss⟩ := hBRL.exists_posDef_storage_of_minimal S hC hO K hr hball
  have hdet : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hPd.isUnit
  refine ⟨hK, schurStable_map_toComplex.mp hKstab, P, hPd.posSemidef, fun ξ hξ ↦ ?_, hdiss⟩
  -- `P` is invertible, so its kernel is `0`.
  rw [LinearMap.mem_ker] at hξ ⊢
  have h := congrArg (toEuclideanLin P⁻¹) hξ
  rw [← LinearMap.comp_apply, ← toLpLin_mul_same, nonsing_inv_mul _ hdet, toLpLin_one,
    LinearMap.id_apply, map_zero] at h
  rw [h, map_zero]

/-- Proposition 4.2.9 (a): for a controllable and observable system with `B_C(K, r) ⊆ S_C(G)`,
if `‖D^K‖ < 1/r` and `‖f(ξ) − Kξ‖ ≤ r‖ξ‖` for all `ξ`, then `(A, B, C, D, f)` is globally
stable. -/
theorem BoundedRealLemma.isGloballyStable_of_minimal (hBRL : BoundedRealLemma)
    {S : LinearSystem 𝕜 m n p} (hC : S.Controllable) (hO : S.Observable)
    {K : Matrix (Fin m) (Fin p) 𝕜} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball (K.map (toComplex 𝕜)) r ⊆ S.stabilizingFeedback)
    {f : EuclideanSpace 𝕜 (Fin p) → EuclideanSpace 𝕜 (Fin m)}
    (hDK : ‖(S.loopShift K).D‖ < 1 / r) (hf : ∀ ξ, ‖f ξ - toEuclideanLin K ξ‖ ≤ r * ‖ξ‖) :
    S.IsGloballyStable f :=
  proposition421a S K r f hr (hBRL.certificate_of_minimal S hC hO K hr hball) hDK hf

/-- Proposition 4.2.9 (b): for a controllable and observable system with `B_C(K, r) ⊆ S_C(G)`,
if `p ≥ 1`, `f` is continuous, `‖D^K‖ < 1/r` and `‖f(ξ) − Kξ‖ < r‖ξ‖` for all `ξ ≠ 0`, then
`(A, B, C, D, f)` is globally asymptotically stable. -/
theorem BoundedRealLemma.isGloballyAsymptoticallyStable_of_minimal (hBRL : BoundedRealLemma)
    {S : LinearSystem 𝕜 m n p} (hp : p ≠ 0) (hC : S.Controllable) (hO : S.Observable)
    {K : Matrix (Fin m) (Fin p) 𝕜} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball (K.map (toComplex 𝕜)) r ⊆ S.stabilizingFeedback)
    {f : EuclideanSpace 𝕜 (Fin p) → EuclideanSpace 𝕜 (Fin m)} (hfc : Continuous f)
    (hDK : ‖(S.loopShift K).D‖ < 1 / r)
    (hf : ∀ ξ, ξ ≠ 0 → ‖f ξ - toEuclideanLin K ξ‖ < r * ‖ξ‖) :
    S.IsGloballyAsymptoticallyStable f :=
  proposition421b S K r f hp hr (hBRL.certificate_of_minimal S hC hO K hr hball) hfc hDK hf

/-- Proposition 4.2.9 (c): for a controllable and observable system with `B_C(K, r) ⊆ S_C(G)`,
if some `δ > 0` gives `‖f(ξ) − Kξ‖ ≤ (r − δ)‖ξ‖` for all `ξ`, then `(A, B, C, D, f)` is globally
exponentially stable. -/
theorem BoundedRealLemma.isGloballyExponentiallyStable_of_minimal (hBRL : BoundedRealLemma)
    {S : LinearSystem 𝕜 m n p} (hC : S.Controllable) (hO : S.Observable)
    {K : Matrix (Fin m) (Fin p) 𝕜} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball (K.map (toComplex 𝕜)) r ⊆ S.stabilizingFeedback)
    {f : EuclideanSpace 𝕜 (Fin p) → EuclideanSpace 𝕜 (Fin m)}
    (hf : ∃ δ : ℝ, 0 < δ ∧ ∀ ξ, ‖f ξ - toEuclideanLin K ξ‖ ≤ (r - δ) * ‖ξ‖) :
    S.IsGloballyExponentiallyStable f := by
  have hcert := hBRL.certificate_of_minimal S hC hO K hr hball
  -- `A_K = A + (BK(I − DK)⁻¹)C` is Schur stable, so `(A, B, C, D)` is detectable.
  have hD : S.Detectable :=
    LinearSystem.detectable_iff.mpr ⟨S.B * K * (1 - S.D * K)⁻¹, hcert.schurStable⟩
  exact proposition421c S K r f hr hD hcert hf

/-- Proposition 5.3.5, for controllable and observable systems (Finding F2): if
`B_C(K, r) ⊆ S_C(G)` and some `α ∈ K∞` gives `‖f(ξ) − Kξ‖ ≤ r‖ξ‖ − α(‖ξ‖)` for all `ξ`, then
`(A, B, C, D, f)` is ISS. -/
theorem BoundedRealLemma.isISS_of_minimal (hBRL : BoundedRealLemma) {S : LinearSystem 𝕜 m n p}
    (hC : S.Controllable) (hO : S.Observable) {K : Matrix (Fin m) (Fin p) 𝕜} {r : ℝ}
    (hr : 0 < r) (hball : Metric.ball (K.map (toComplex 𝕜)) r ⊆ S.stabilizingFeedback)
    {f : EuclideanSpace 𝕜 (Fin p) → EuclideanSpace 𝕜 (Fin m)}
    (hf : ∃ α : NNReal → NNReal, IsClassKInf α ∧
      ∀ ξ, ‖f ξ - toEuclideanLin K ξ‖ ≤ r * ‖ξ‖ - α ‖ξ‖₊) :
    S.IsISS f := by
  have hcert := hBRL.certificate_of_minimal S hC hO K hr hball
  -- `A_K = A + (BK(I − DK)⁻¹)C` is Schur stable, so `(A, B, C, D)` is detectable.
  have hD : S.Detectable :=
    LinearSystem.detectable_iff.mpr ⟨S.B * K * (1 - S.D * K)⁻¹, hcert.schurStable⟩
  exact theorem531 S K r f hr hD hcert hf

end LureStability
