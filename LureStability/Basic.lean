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

/-- Deliberately unproved: CI must reject it. -/
theorem gate_check_sorry : (1 : ℝ) = 2 := sorry

end LureStability
