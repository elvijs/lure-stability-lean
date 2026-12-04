module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

/-!
# Basic

Foundations shared by the rest of the formalisation. The example below checks that the
project builds against Mathlib.
-/

@[expose] public section

example : (2 : ℝ) + 2 = 4 := by norm_num
