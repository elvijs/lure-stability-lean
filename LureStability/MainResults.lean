module

public import LureStability.BallConditionISS
public import LureStability.BoundedRealQuadraticForm
public import LureStability.CircleCriterion

/-!
# Proposition 4.2.1 and Theorem 5.3.1 as stated in the thesis

Phase 3 proved Proposition 4.2.1 (p. 43) and Theorem 5.3.1 (p. 70) from the certificate
(`proposition421a`, `proposition421b`, `proposition421c` and `theorem531`). Lemma 3.2.8
(`BoundedRealLemma.certificate`) derives the certificate from the thesis's hypotheses:

* `(A, B, C, D)` is stabilizable and detectable,
* `B_C(K, r) ⊆ S_C(G)`, where `B_C(K, r)` is the ball of complex matrices around `K`
  (Finding F1), and
* `‖G^K(z₀)‖ < 1/r` for some `|z₀| = 1`, where `G^K` is the transfer function of the
  loop-shifted system.

Together they give the results as the thesis states them, from the named hypothesis
`BoundedRealLemma`. Part (b) of Proposition 4.2.1 assumes `p ≥ 1`, as the certificate form does.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace LureStability

variable {𝕜 : Type*} [RCLike 𝕜] {m n p : ℕ}

/-- Proposition 4.2.1 (a): if `‖D^K‖ < 1/r` and `‖f(ξ) − Kξ‖ ≤ r‖ξ‖` for all `ξ`, then
`(A, B, C, D, f)` is globally stable. -/
theorem BoundedRealLemma.isGloballyStable (hBRL : BoundedRealLemma)
    {S : LinearSystem 𝕜 m n p} (hS : S.Stabilizable) (hD : S.Detectable)
    {K : Matrix (Fin m) (Fin p) 𝕜} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball (K.map (toComplex 𝕜)) r ⊆ S.stabilizingFeedback)
    (hz₀ : ∃ z₀ : ℂ, ‖z₀‖ = 1 ∧
      ‖(S.complexify.loopShift (K.map (toComplex 𝕜))).transferFunction z₀‖ < 1 / r)
    {f : EuclideanSpace 𝕜 (Fin p) → EuclideanSpace 𝕜 (Fin m)}
    (hDK : ‖(S.loopShift K).D‖ < 1 / r) (hf : ∀ ξ, ‖f ξ - toEuclideanLin K ξ‖ ≤ r * ‖ξ‖) :
    S.IsGloballyStable f :=
  proposition421a S K r f hr (hBRL.certificate S hS hD K hr hball hz₀) hDK hf

/-- Proposition 4.2.1 (b): if `p ≥ 1`, `f` is continuous, `‖D^K‖ < 1/r` and
`‖f(ξ) − Kξ‖ < r‖ξ‖` for all `ξ ≠ 0`, then `(A, B, C, D, f)` is globally asymptotically
stable. -/
theorem BoundedRealLemma.isGloballyAsymptoticallyStable (hBRL : BoundedRealLemma)
    {S : LinearSystem 𝕜 m n p} (hp : p ≠ 0) (hS : S.Stabilizable) (hD : S.Detectable)
    {K : Matrix (Fin m) (Fin p) 𝕜} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball (K.map (toComplex 𝕜)) r ⊆ S.stabilizingFeedback)
    (hz₀ : ∃ z₀ : ℂ, ‖z₀‖ = 1 ∧
      ‖(S.complexify.loopShift (K.map (toComplex 𝕜))).transferFunction z₀‖ < 1 / r)
    {f : EuclideanSpace 𝕜 (Fin p) → EuclideanSpace 𝕜 (Fin m)} (hfc : Continuous f)
    (hDK : ‖(S.loopShift K).D‖ < 1 / r)
    (hf : ∀ ξ, ξ ≠ 0 → ‖f ξ - toEuclideanLin K ξ‖ < r * ‖ξ‖) :
    S.IsGloballyAsymptoticallyStable f :=
  proposition421b S K r f hp hr (hBRL.certificate S hS hD K hr hball hz₀) hfc hDK hf

/-- Proposition 4.2.1 (c): if some `δ > 0` gives `‖f(ξ) − Kξ‖ ≤ (r − δ)‖ξ‖` for all `ξ`, then
`(A, B, C, D, f)` is globally exponentially stable. -/
theorem BoundedRealLemma.isGloballyExponentiallyStable (hBRL : BoundedRealLemma)
    {S : LinearSystem 𝕜 m n p} (hS : S.Stabilizable) (hD : S.Detectable)
    {K : Matrix (Fin m) (Fin p) 𝕜} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball (K.map (toComplex 𝕜)) r ⊆ S.stabilizingFeedback)
    (hz₀ : ∃ z₀ : ℂ, ‖z₀‖ = 1 ∧
      ‖(S.complexify.loopShift (K.map (toComplex 𝕜))).transferFunction z₀‖ < 1 / r)
    {f : EuclideanSpace 𝕜 (Fin p) → EuclideanSpace 𝕜 (Fin m)}
    (hf : ∃ δ : ℝ, 0 < δ ∧ ∀ ξ, ‖f ξ - toEuclideanLin K ξ‖ ≤ (r - δ) * ‖ξ‖) :
    S.IsGloballyExponentiallyStable f :=
  proposition421c S K r f hr hD (hBRL.certificate S hS hD K hr hball hz₀) hf

/-- Theorem 5.3.1: if some `α ∈ K∞` gives `‖f(ξ) − Kξ‖ ≤ r‖ξ‖ − α(‖ξ‖)` for all `ξ`, then
`(A, B, C, D, f)` is ISS. -/
theorem BoundedRealLemma.isISS (hBRL : BoundedRealLemma) {S : LinearSystem 𝕜 m n p}
    (hS : S.Stabilizable) (hD : S.Detectable) {K : Matrix (Fin m) (Fin p) 𝕜} {r : ℝ}
    (hr : 0 < r) (hball : Metric.ball (K.map (toComplex 𝕜)) r ⊆ S.stabilizingFeedback)
    (hz₀ : ∃ z₀ : ℂ, ‖z₀‖ = 1 ∧
      ‖(S.complexify.loopShift (K.map (toComplex 𝕜))).transferFunction z₀‖ < 1 / r)
    {f : EuclideanSpace 𝕜 (Fin p) → EuclideanSpace 𝕜 (Fin m)}
    (hf : ∃ α : NNReal → NNReal, IsClassKInf α ∧
      ∀ ξ, ‖f ξ - toEuclideanLin K ξ‖ ≤ r * ‖ξ‖ - α ‖ξ‖₊) :
    S.IsISS f :=
  theorem531 S K r f hr hD (hBRL.certificate S hS hD K hr hball hz₀) hf

end LureStability
