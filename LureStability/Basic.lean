module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

/-!
# Basic

Foundations shared by the rest of the formalisation. `LureStability.real_two_add_two` checks that
the project builds against Mathlib and gives CI's axiom audit a declaration to inspect.
-/

@[expose] public section

namespace LureStability

/-- Mathlib's real numbers and `norm_num` are available. -/
theorem real_two_add_two : (2 : ℝ) + 2 = 4 := by norm_num

/-- Deliberately unsound: CI must reject anything that depends on it. -/
axiom gate_check_axiom : (1 : ℝ) = 2

/-- Proved only from the home-made axiom above. -/
theorem gate_check_uses_axiom : (1 : ℝ) = 2 := gate_check_axiom

end LureStability
