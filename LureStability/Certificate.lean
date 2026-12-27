module

public import LureStability.ISS
public import LureStability.LoopShift

/-!
# The main results of Part I, stated from the certificate

Definition 4.1.2 (p. 42), and the statements of Proposition 4.2.1 (p. 42) and Theorem 5.3.1
(p. 70) with the *certificate* in place of the ball condition, as `Prop`-valued definitions.
Later stages prove them.

The certificate for `(A, B, C, D)`, `K` and `r` (`LinearSystem.Certificate`) is what the proofs
of Proposition 4.2.1 and Theorem 5.3.1 take from their hypotheses:

* `K` is admissible and `A_K` is Schur stable, which `K ∈ S_C(G)` provides, and
* the conclusion of Lemma 3.2.8: a positive semi-definite `P` with `ker P ⊆ ker C` such that
  `V(ξ) := ⟨Pξ, ξ⟩` satisfies `V(x(t + 1)) − V(x(t)) ≤ ‖u(t) − Ky(t)‖² − r²‖y(t)‖²` along every
  trajectory `(u, x, y)` of `(A, B, C, D)`.

Lemma 3.2.8 states the kernel condition as a projection `Π` with `ker Π ⊆ ker C` and
`V(ξ) ≥ c‖Πξ‖²`. For positive semi-definite `P` the two are equivalent by Lemma 2.2.1
(`exists_projection_of_posSemidef`). Stage 4.6 derives the certificate from the thesis's
hypotheses, which gives Proposition 4.2.1 and Theorem 5.3.1 as the thesis states them.
-/

@[expose] public section

open Filter Matrix RCLike Topology
open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator NNReal

namespace LureStability

namespace LinearSystem

variable {𝕜 : Type*} [RCLike 𝕜] {m n p : ℕ}

/-- Definition 4.1.2 (1): the Lur'e system `(A, B, C, D, f)` is globally stable if some `c > 0`
gives `‖x(t)‖ ≤ c‖x(0)‖` and `‖y(t)‖ ≤ c‖x(0)‖` for all `t` and all
`(x, y) ∈ 𝔅(A, B, C, D, f)`. -/
def IsGloballyStable (S : LinearSystem 𝕜 m n p)
    (f : EuclideanSpace 𝕜 (Fin p) → EuclideanSpace 𝕜 (Fin m)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ x y, (x, y) ∈ S.lureBehaviour f → ∀ t,
    ‖x t‖ ≤ c * ‖x 0‖ ∧ ‖y t‖ ≤ c * ‖x 0‖

/-- Definition 4.1.2 (2): the Lur'e system `(A, B, C, D, f)` is globally asymptotically stable if
it is globally stable and `x(t) → 0` and `y(t) → 0` for all `(x, y) ∈ 𝔅(A, B, C, D, f)`. -/
def IsGloballyAsymptoticallyStable (S : LinearSystem 𝕜 m n p)
    (f : EuclideanSpace 𝕜 (Fin p) → EuclideanSpace 𝕜 (Fin m)) : Prop :=
  S.IsGloballyStable f ∧ ∀ x y, (x, y) ∈ S.lureBehaviour f →
    Tendsto x atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 0)

/-- Definition 4.1.2 (3): the Lur'e system `(A, B, C, D, f)` is globally exponentially stable if
it is globally stable and some `c > 0` and `a ∈ (0, 1)` give `‖x(t)‖ ≤ c aᵗ ‖x(0)‖` and
`‖y(t)‖ ≤ c aᵗ ‖x(0)‖` for all `t` and all `(x, y) ∈ 𝔅(A, B, C, D, f)`. -/
def IsGloballyExponentiallyStable (S : LinearSystem 𝕜 m n p)
    (f : EuclideanSpace 𝕜 (Fin p) → EuclideanSpace 𝕜 (Fin m)) : Prop :=
  S.IsGloballyStable f ∧ ∃ c : ℝ, 0 < c ∧ ∃ a ∈ Set.Ioo (0 : ℝ) 1, ∀ x y,
    (x, y) ∈ S.lureBehaviour f → ∀ t,
      ‖x t‖ ≤ c * a ^ t * ‖x 0‖ ∧ ‖y t‖ ≤ c * a ^ t * ‖x 0‖

/-- The certificate for `(A, B, C, D)`, `K` and `r`: `K` is admissible, `A_K` is Schur stable,
and some positive semi-definite `P` with `ker P ⊆ ker C` makes `V(ξ) := ⟨Pξ, ξ⟩` satisfy
`V(x(t + 1)) − V(x(t)) ≤ ‖u(t) − Ky(t)‖² − r²‖y(t)‖²` along every trajectory `(u, x, y)` of
`(A, B, C, D)`. -/
structure Certificate (S : LinearSystem 𝕜 m n p) (K : Matrix (Fin m) (Fin p) 𝕜) (r : ℝ) :
    Prop where
  admissible : K ∈ admissibleFeedback S.D
  schurStable : SchurStable (S.loopShift K).A
  exists_storage : ∃ P : Matrix (Fin n) (Fin n) 𝕜, P.PosSemidef ∧
    LinearMap.ker (toEuclideanLin P) ≤ LinearMap.ker (toEuclideanLin S.C) ∧
    ∀ u x y, (u, x, y) ∈ S.behaviour → ∀ t,
      re ⟪x (t + 1), toEuclideanLin P (x (t + 1))⟫_𝕜 - re ⟪x t, toEuclideanLin P (x t)⟫_𝕜 ≤
        ‖u t - toEuclideanLin K (y t)‖ ^ 2 - r ^ 2 * ‖y t‖ ^ 2

end LinearSystem

variable (𝕜 : Type*) [RCLike 𝕜]

/-- Proposition 4.2.1 (a), from the certificate: if `‖D^K‖ < 1/r` and `‖f(ξ) − Kξ‖ ≤ r‖ξ‖` for
all `ξ`, then `(A, B, C, D, f)` is globally stable. Here `D^K = (I − DK)⁻¹D` is the feedthrough
of the loop-shifted system. -/
def Proposition421a : Prop :=
  ∀ ⦃m n p : ℕ⦄ (S : LinearSystem 𝕜 m n p) (K : Matrix (Fin m) (Fin p) 𝕜) (r : ℝ)
    (f : EuclideanSpace 𝕜 (Fin p) → EuclideanSpace 𝕜 (Fin m)),
    0 < r → S.Certificate K r → ‖(S.loopShift K).D‖ < 1 / r →
    (∀ ξ, ‖f ξ - toEuclideanLin K ξ‖ ≤ r * ‖ξ‖) → S.IsGloballyStable f

/-- Proposition 4.2.1 (b), from the certificate: if `f` is continuous, `‖D^K‖ < 1/r` and
`‖f(ξ) − Kξ‖ < r‖ξ‖` for all `ξ ≠ 0`, then `(A, B, C, D, f)` is globally asymptotically
stable. It assumes `p ≥ 1`, as the thesis does throughout: for `p = 0` the condition on `f` is
empty, `f(0)` can be nonzero, and the conclusion fails. -/
def Proposition421b : Prop :=
  ∀ ⦃m n p : ℕ⦄ (S : LinearSystem 𝕜 m n p) (K : Matrix (Fin m) (Fin p) 𝕜) (r : ℝ)
    (f : EuclideanSpace 𝕜 (Fin p) → EuclideanSpace 𝕜 (Fin m)),
    p ≠ 0 → 0 < r → S.Certificate K r → Continuous f → ‖(S.loopShift K).D‖ < 1 / r →
    (∀ ξ, ξ ≠ 0 → ‖f ξ - toEuclideanLin K ξ‖ < r * ‖ξ‖) →
    S.IsGloballyAsymptoticallyStable f

/-- Proposition 4.2.1 (c), from the certificate, for a detectable system: if some `δ > 0` gives
`‖f(ξ) − Kξ‖ ≤ (r − δ)‖ξ‖` for all `ξ`, then `(A, B, C, D, f)` is globally exponentially
stable. -/
def Proposition421c : Prop :=
  ∀ ⦃m n p : ℕ⦄ (S : LinearSystem 𝕜 m n p) (K : Matrix (Fin m) (Fin p) 𝕜) (r : ℝ)
    (f : EuclideanSpace 𝕜 (Fin p) → EuclideanSpace 𝕜 (Fin m)),
    0 < r → S.Detectable → S.Certificate K r →
    (∃ δ : ℝ, 0 < δ ∧ ∀ ξ, ‖f ξ - toEuclideanLin K ξ‖ ≤ (r - δ) * ‖ξ‖) →
    S.IsGloballyExponentiallyStable f

/-- Theorem 5.3.1, from the certificate, for a detectable system: if some `α ∈ K∞` gives
`‖f(ξ) − Kξ‖ ≤ r‖ξ‖ − α(‖ξ‖)` for all `ξ`, then `(A, B, C, D, f)` is ISS. -/
def Theorem531 : Prop :=
  ∀ ⦃m n p : ℕ⦄ (S : LinearSystem 𝕜 m n p) (K : Matrix (Fin m) (Fin p) 𝕜) (r : ℝ)
    (f : EuclideanSpace 𝕜 (Fin p) → EuclideanSpace 𝕜 (Fin m)),
    0 < r → S.Detectable → S.Certificate K r →
    (∃ α : ℝ≥0 → ℝ≥0, IsClassKInf α ∧ ∀ ξ, ‖f ξ - toEuclideanLin K ξ‖ ≤ r * ‖ξ‖ - α ‖ξ‖₊) →
    S.IsISS f

end LureStability
