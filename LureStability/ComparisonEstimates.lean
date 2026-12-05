module

public import LureStability.Comparison

/-!
# Estimates with comparison functions

Lemmas 5.1.7–5.1.9 (pp. 61–62), on combining `K∞` functions in sums and products:

* Lemma 5.1.7: `IsClassKInf.exists_sub_add_le_max`, which turns `(id − α)(x) + γ(y)` into a
  maximum.
* Lemma 5.1.8: `IsClassKInf.map_add_le`, splitting `α(x + y)`.
* Lemma 5.1.9: `IsClassKInf.exists_mul_le`, a Young-type inequality `xy ≤ xα(x) + γ(y)`.
-/

@[expose] public section

open scoped NNReal

namespace LureStability.IsClassKInf

variable {α γ : ℝ≥0 → ℝ≥0}

/-- If `id − α` is of class `K∞`, then `α ≤ id`. -/
theorem le_self_of_sub (hα : IsClassKInf α) (hid : IsClassKInf fun s ↦ s - α s) (s : ℝ≥0) :
    α s ≤ s := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s) with h | h
  · rw [← h, hα.map_zero]
  · have h1 : 0 - α 0 < s - α s := hid.strictMono h
    rw [hα.map_zero, zero_tsub, tsub_pos_iff_lt] at h1
    exact h1.le

/-- Lemma 5.1.7: for `α, γ ∈ K∞` with `id − α ∈ K∞` there are `α̃, γ̃ ∈ K∞` with `α̃ < id` on
`(0, ∞)` and `(id − α)(x) + γ(y) ≤ α̃(x) ∨ γ̃(y)`. As in the thesis,
`α̃ := ½ id + ½ (id − α)` and `γ̃ := (id − α) ∘ α⁻¹ ∘ 2γ + γ`. -/
theorem exists_sub_add_le_max (hα : IsClassKInf α) (hγ : IsClassKInf γ)
    (hid : IsClassKInf fun s ↦ s - α s) :
    ∃ α' γ' : ℝ≥0 → ℝ≥0, IsClassKInf α' ∧ IsClassKInf γ' ∧ (∀ x, 0 < x → α' x < x) ∧
      ∀ x y, x - α x + γ y ≤ max (α' x) (γ' y) := by
  obtain ⟨β, hβ, hβα, -⟩ := hα.exists_inverse
  have hle := hα.le_self_of_sub hid
  refine ⟨fun x ↦ x / 2 + (x - α x) / 2, fun y ↦ β (2 * γ y) - α (β (2 * γ y)) + γ y,
    isClassKInf_div_two.add (isClassKInf_div_two.comp hid),
    (hid.comp (hβ.comp (isClassKInf_two_mul.comp hγ))).add hγ, fun x hx ↦ ?_, fun x y ↦ ?_⟩
  · -- `x − α(x) < x`, since `α(x) > 0`.
    have hαx : 0 < α x := by simpa [hα.map_zero] using hα.strictMono hx
    calc x / 2 + (x - α x) / 2 < x / 2 + x / 2 :=
          add_lt_add_of_le_of_lt le_rfl
            ((div_lt_div_iff_of_pos_right two_pos).mpr (tsub_lt_self hx hαx))
      _ = x := add_halves x
  rcases le_or_gt (γ y) (α x / 2) with h | h
  · -- `γ(y) ≤ α(x)/2`: then `(id − α)(x) + γ(y) ≤ x − α(x)/2 = α̃(x)`.
    refine le_max_of_le_left ?_
    have h1 : (γ y : ℝ) ≤ α x / 2 := by exact_mod_cast h
    have h2 : ((x - α x : ℝ≥0) : ℝ) = x - α x := NNReal.coe_sub (hle x)
    rw [← NNReal.coe_le_coe]
    push_cast [h2]
    linarith
  · -- `γ(y) > α(x)/2`: then `x < α⁻¹(2γ(y))`, so `(id − α)(x) < (id − α)(α⁻¹(2γ(y)))`.
    refine le_max_of_le_right ?_
    have hlt : α x < 2 * γ y := by
      rw [div_lt_iff₀ two_pos] at h
      rwa [mul_comm] at h
    have hx : x < β (2 * γ y) := by
      calc x = β (α x) := (hβα x).symm
        _ < β (2 * γ y) := hβ.strictMono hlt
    have h3 : x - α x < β (2 * γ y) - α (β (2 * γ y)) := hid.strictMono hx
    exact add_le_add h3.le le_rfl

/-- Lemma 5.1.8: for `α ∈ K∞` and `ε > 0`, `α(x + y) ≤ α((1 + ε)x) + α(ky)` with the thesis's
`k = 1 + 1/ε`. -/
theorem map_add_le (hα : IsClassKInf α) {ε : ℝ≥0} (hε : 0 < ε) (x y : ℝ≥0) :
    α (x + y) ≤ α ((1 + ε) * x) + α ((1 + ε⁻¹) * y) := by
  -- `x + y ≤ (1 + ε)x ∨ ky`, as in the thesis.
  have key : x + y ≤ max ((1 + ε) * x) ((1 + ε⁻¹) * y) := by
    rcases le_total y (ε * x) with h | h
    · refine le_max_of_le_left ?_
      calc x + y ≤ x + ε * x := add_le_add le_rfl h
        _ = (1 + ε) * x := by ring
    · refine le_max_of_le_right ?_
      have hx : x ≤ ε⁻¹ * y := (le_inv_mul_iff₀ hε).mpr h
      calc x + y ≤ ε⁻¹ * y + y := add_le_add hx le_rfl
        _ = (1 + ε⁻¹) * y := by ring
  calc α (x + y) ≤ α (max ((1 + ε) * x) ((1 + ε⁻¹) * y)) := hα.strictMono.monotone key
    _ = max (α ((1 + ε) * x)) (α ((1 + ε⁻¹) * y)) := hα.toIsClassK.map_max _ _
    _ ≤ α ((1 + ε) * x) + α ((1 + ε⁻¹) * y) := max_le le_self_add le_add_self

/-- Lemma 5.1.9: for `α ∈ K∞` there is `γ ∈ K∞` with `xy ≤ xα(x) + γ(y)`. As in the thesis,
`γ(y) := y α⁻¹(y)`. -/
theorem exists_mul_le (hα : IsClassKInf α) :
    ∃ γ : ℝ≥0 → ℝ≥0, IsClassKInf γ ∧ ∀ x y, x * y ≤ x * α x + γ y := by
  obtain ⟨β, hβ, hβα, -⟩ := hα.exists_inverse
  refine ⟨fun y ↦ y * β y, isClassKInf_id.mul hβ, fun x y ↦ ?_⟩
  rcases le_total y (α x) with h | h
  · exact (mul_le_mul_of_nonneg_left h zero_le).trans le_self_add
  · -- `y ≥ α(x)` gives `x ≤ α⁻¹(y)`.
    have hx : x ≤ β y := (hβα x).symm.le.trans (hβ.strictMono.monotone h)
    calc x * y ≤ β y * y := mul_le_mul_of_nonneg_right hx zero_le
      _ = y * β y := mul_comm _ _
      _ ≤ x * α x + y * β y := le_add_self

end LureStability.IsClassKInf
