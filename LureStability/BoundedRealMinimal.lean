module

public import LureStability.Controllability

/-!
# The bounded real lemma for minimal systems

Lemma 2.2.4 is cited: Haddad and Bernstein [22, Lemma 3.1] prove it over `ℝ`, and the thesis
extends it to `ℂ` by inspection. Here it is the named hypothesis `BoundedRealLemmaMinimal`, over
`ℝ` as in its source, and in dissipation-inequality form. A controllable and observable real
system with `‖G‖_H∞ ≤ 1` has a positive semi-definite `P` with
`⟨P(Aξ + Bu), Aξ + Bu⟩ − ⟨Pξ, ξ⟩ ≤ ‖u‖² − ‖Cξ + Du‖²` for all `ξ` and `u`
(`LinearSystem.IsDissipative`). The bounded real equations of Lemma 2.2.4 give this inequality
with slack `‖Lξ + Wu‖²`.

Unlike Lemma 2.2.3 (`BoundedRealLemma`), it needs no `z₀` on the unit circle with `‖G(z₀)‖ < 1`.
-/

@[expose] public section

namespace LureStability

/-- Lemma 2.2.4 over `ℝ` (Haddad–Bernstein [22, Lemma 3.1]), in dissipation-inequality form. A
controllable and observable real system with `‖G‖_H∞ ≤ 1` has a positive semi-definite `P` with
`V(Aξ + Bu) − V(ξ) ≤ ‖u‖² − ‖Cξ + Du‖²`. This is a named hypothesis; it is not proved here. -/
def BoundedRealLemmaMinimal : Prop :=
  ∀ ⦃m n p : ℕ⦄ (S : LinearSystem ℝ m n p), S.Controllable → S.Observable →
    hInfNorm S.complexify.transferFunction ≤ 1 →
    ∃ P : Matrix (Fin n) (Fin n) ℝ, P.PosSemidef ∧ S.IsDissipative P

end LureStability
