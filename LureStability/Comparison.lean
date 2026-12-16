module

public import Mathlib.Order.Filter.AtTopBot.Field
public import Mathlib.Order.Filter.AtTopBot.Map
public import Mathlib.Order.Hom.Set
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Comparison functions

Section 5.1. The classes `K`, `K∞` and (discrete-time) `KL` of comparison functions on
`[0, ∞)`, which is `ℝ≥0` here, and `K∞`-equivalence of functions into `[0, ∞)`.

* Lemma 5.1.1: `IsClassK.add`, `.mul`, `.comp`, `.min`, `.max`, `.finset_inf'` and `.finset_sup'`.
* Lemma 5.1.2: the same for `IsClassKInf`, and `IsClassKInf.exists_inverse`.
* Lemma 5.1.3: `IsClassK.map_min` and `IsClassK.map_max`.
* Lemma 5.1.4: `kInfEquiv_equivalence`.
* Lemma 5.1.5: `kInfEquiv_add_max`.
* Lemma 5.1.6: `IsClassKInf.exists_le_and_sub`.
* Lemma 5.1.13: `IsClassK.comp_isClassKL`.
-/

@[expose] public section

open Filter Topology
open scoped NNReal

namespace LureStability

/-- Class `K` (§5.1): continuous, strictly increasing `α : [0, ∞) → [0, ∞)` with `α(0) = 0`. -/
structure IsClassK (α : ℝ≥0 → ℝ≥0) : Prop where
  continuous : Continuous α
  strictMono : StrictMono α
  map_zero : α 0 = 0

/-- Class `K∞` (§5.1): the unbounded functions of class `K`. -/
structure IsClassKInf (α : ℝ≥0 → ℝ≥0) : Prop extends IsClassK α where
  tendsto_atTop : Tendsto α atTop atTop

/-- Class `KL` in discrete time (§5.1): `β(·, t)` is of class `K` for each `t`, and `β(s, ·)` is
non-increasing with limit `0` for each `s`. -/
structure IsClassKL (β : ℝ≥0 → ℕ → ℝ≥0) : Prop where
  isClassK : ∀ t, IsClassK fun s ↦ β s t
  antitone : ∀ s, Antitone (β s)
  tendsto_zero : ∀ s, Tendsto (β s) atTop (𝓝 0)

variable {α β : ℝ≥0 → ℝ≥0}

namespace IsClassK

/-- Lemma 5.1.1, sums. -/
protected theorem add (hα : IsClassK α) (hβ : IsClassK β) : IsClassK fun s ↦ α s + β s where
  continuous := hα.continuous.add hβ.continuous
  strictMono := hα.strictMono.add hβ.strictMono
  map_zero := by simp [hα.map_zero, hβ.map_zero]

/-- Lemma 5.1.1, products. -/
protected theorem mul (hα : IsClassK α) (hβ : IsClassK β) : IsClassK fun s ↦ α s * β s where
  continuous := hα.continuous.mul hβ.continuous
  strictMono := fun _ _ h ↦ mul_lt_mul'' (hα.strictMono h) (hβ.strictMono h) zero_le zero_le
  map_zero := by simp [hα.map_zero]

/-- Lemma 5.1.1, compositions. -/
protected theorem comp (hα : IsClassK α) (hβ : IsClassK β) : IsClassK (α ∘ β) where
  continuous := hα.continuous.comp hβ.continuous
  strictMono := hα.strictMono.comp hβ.strictMono
  map_zero := by simp [hβ.map_zero, hα.map_zero]

/-- Lemma 5.1.1, minima of two functions. -/
protected theorem min (hα : IsClassK α) (hβ : IsClassK β) : IsClassK fun s ↦ min (α s) (β s) where
  continuous := hα.continuous.min hβ.continuous
  strictMono := fun _ _ h ↦ min_lt_min (hα.strictMono h) (hβ.strictMono h)
  map_zero := by simp [hα.map_zero, hβ.map_zero]

/-- Lemma 5.1.1, maxima of two functions. -/
protected theorem max (hα : IsClassK α) (hβ : IsClassK β) : IsClassK fun s ↦ max (α s) (β s) where
  continuous := hα.continuous.max hβ.continuous
  strictMono := fun _ _ h ↦ max_lt_max (hα.strictMono h) (hβ.strictMono h)
  map_zero := by simp [hα.map_zero, hβ.map_zero]

/-- Lemma 5.1.1, minima of finitely many functions. -/
theorem finset_inf' {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {α : ι → ℝ≥0 → ℝ≥0}
    (hα : ∀ i ∈ s, IsClassK (α i)) : IsClassK (s.inf' hs α) :=
  Finset.inf'_induction hs α (fun _ h₁ _ h₂ ↦ h₁.min h₂) hα

/-- Lemma 5.1.1, maxima of finitely many functions. -/
theorem finset_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {α : ι → ℝ≥0 → ℝ≥0}
    (hα : ∀ i ∈ s, IsClassK (α i)) : IsClassK (s.sup' hs α) :=
  Finset.sup'_induction hs α (fun _ h₁ _ h₂ ↦ h₁.max h₂) hα

/-- Lemma 5.1.3, minima: `α(a ∧ b) = α(a) ∧ α(b)`. -/
theorem map_min (hα : IsClassK α) (a b : ℝ≥0) : α (min a b) = min (α a) (α b) :=
  hα.strictMono.monotone.map_min

/-- Lemma 5.1.3, maxima: `α(a ∨ b) = α(a) ∨ α(b)`. -/
theorem map_max (hα : IsClassK α) (a b : ℝ≥0) : α (max a b) = max (α a) (α b) :=
  hα.strictMono.monotone.map_max

end IsClassK

theorem isClassKInf_id : IsClassKInf id :=
  ⟨⟨continuous_id, strictMono_id, rfl⟩, tendsto_id⟩

theorem isClassKInf_div_two : IsClassKInf fun s ↦ s / 2 :=
  ⟨⟨continuous_id.div_const 2, fun _ _ h ↦ (div_lt_div_iff_of_pos_right two_pos).mpr h,
    zero_div 2⟩, tendsto_id.atTop_div_const two_pos⟩

theorem isClassKInf_two_mul : IsClassKInf fun s ↦ 2 * s :=
  ⟨⟨continuous_const.mul continuous_id, fun _ _ h ↦ mul_lt_mul_of_pos_left h two_pos,
    mul_zero 2⟩, tendsto_id.const_mul_atTop two_pos⟩

theorem isClassKInf_const_mul {c : ℝ≥0} (hc : 0 < c) : IsClassKInf fun s ↦ c * s :=
  ⟨⟨continuous_const.mul continuous_id, fun _ _ h ↦ mul_lt_mul_of_pos_left h hc,
    mul_zero c⟩, tendsto_id.const_mul_atTop hc⟩

namespace IsClassKInf

/-- Lemma 5.1.2, sums. -/
protected theorem add (hα : IsClassKInf α) (hβ : IsClassKInf β) :
    IsClassKInf fun s ↦ α s + β s :=
  { hα.toIsClassK.add hβ.toIsClassK with
    tendsto_atTop := tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_right zero_le)
      hα.tendsto_atTop }

/-- Lemma 5.1.2, products. -/
protected theorem mul (hα : IsClassKInf α) (hβ : IsClassKInf β) :
    IsClassKInf fun s ↦ α s * β s :=
  { hα.toIsClassK.mul hβ.toIsClassK with
    tendsto_atTop := hα.tendsto_atTop.atTop_mul_atTop₀ hβ.tendsto_atTop }

/-- Lemma 5.1.2, compositions. -/
protected theorem comp (hα : IsClassKInf α) (hβ : IsClassKInf β) : IsClassKInf (α ∘ β) :=
  { hα.toIsClassK.comp hβ.toIsClassK with
    tendsto_atTop := hα.tendsto_atTop.comp hβ.tendsto_atTop }

/-- Lemma 5.1.2, minima of two functions. -/
protected theorem min (hα : IsClassKInf α) (hβ : IsClassKInf β) :
    IsClassKInf fun s ↦ min (α s) (β s) :=
  { hα.toIsClassK.min hβ.toIsClassK with
    tendsto_atTop := Filter.tendsto_atTop.2 fun b ↦
      ((Filter.tendsto_atTop.1 hα.tendsto_atTop b).and
        (Filter.tendsto_atTop.1 hβ.tendsto_atTop b)).mono
        fun _ h ↦ le_min h.1 h.2 }

/-- Lemma 5.1.2, maxima of two functions. -/
protected theorem max (hα : IsClassKInf α) (hβ : IsClassKInf β) :
    IsClassKInf fun s ↦ max (α s) (β s) :=
  { hα.toIsClassK.max hβ.toIsClassK with
    tendsto_atTop := tendsto_atTop_mono (fun _ ↦ le_max_left _ _) hα.tendsto_atTop }

/-- Lemma 5.1.2, minima of finitely many functions. -/
theorem finset_inf' {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {α : ι → ℝ≥0 → ℝ≥0}
    (hα : ∀ i ∈ s, IsClassKInf (α i)) : IsClassKInf (s.inf' hs α) :=
  Finset.inf'_induction hs α (fun _ h₁ _ h₂ ↦ h₁.min h₂) hα

/-- Lemma 5.1.2, maxima of finitely many functions. -/
theorem finset_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {α : ι → ℝ≥0 → ℝ≥0}
    (hα : ∀ i ∈ s, IsClassKInf (α i)) : IsClassKInf (s.sup' hs α) :=
  Finset.sup'_induction hs α (fun _ h₁ _ h₂ ↦ h₁.max h₂) hα

/-- Lemma 5.1.2, inverses: a function of class `K∞` has an inverse of class `K∞`. -/
theorem exists_inverse (hα : IsClassKInf α) :
    ∃ α' : ℝ≥0 → ℝ≥0, IsClassKInf α' ∧ (∀ s, α' (α s) = s) ∧ ∀ s, α (α' s) = s := by
  -- `α` is onto, by the intermediate value theorem on `[0, s]` with `α(s)` large.
  have hsurj : Function.Surjective α := fun y ↦ by
    obtain ⟨s, hs⟩ := (hα.tendsto_atTop.eventually (eventually_ge_atTop y)).exists
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc (show (0 : ℝ≥0) ≤ s from zero_le)
      hα.continuous.continuousOn
      ⟨by rw [hα.map_zero]; exact zero_le, hs⟩
    exact ⟨x, hx⟩
  -- The inverse of the order isomorphism `α`.
  refine ⟨(StrictMono.orderIsoOfSurjective α hα.strictMono hsurj).symm,
    ⟨⟨OrderIso.continuous _, OrderIso.strictMono _, ?_⟩, OrderIso.tendsto_atTop _⟩,
    StrictMono.orderIsoOfSurjective_symm_apply_self α hα.strictMono hsurj,
    StrictMono.orderIsoOfSurjective_self_symm_apply α hα.strictMono hsurj⟩
  simpa [hα.map_zero] using
    StrictMono.orderIsoOfSurjective_symm_apply_self α hα.strictMono hsurj 0

/-- Lemma 5.1.6: for `α ∈ K∞` there is `α₁ ∈ K∞` with `α₁ ≤ α` and `id − α₁ ∈ K∞`.

The thesis builds `α₁(x) := min_{s ∈ [0, x]} (α(s) + (x − s)/2)`. Here `α₁` is the inverse of
`γ(y) := α⁻¹(y) + 2y`, which avoids the minimisation: `γ ≥ α⁻¹` gives `α₁ ≤ α`, and
`x = γ(α₁(x))` gives `x − α₁(x) = α⁻¹(α₁(x)) + α₁(x)`, a function of class `K∞` by Lemma 5.1.2. -/
theorem exists_le_and_sub (hα : IsClassKInf α) :
    ∃ α₁ : ℝ≥0 → ℝ≥0, IsClassKInf α₁ ∧ (∀ s, α₁ s ≤ α s) ∧ IsClassKInf fun s ↦ s - α₁ s := by
  obtain ⟨β, hβ, -, hαβ⟩ := hα.exists_inverse
  have hγ : IsClassKInf fun y ↦ β y + y + y := (hβ.add isClassKInf_id).add isClassKInf_id
  obtain ⟨α₁, hα₁, -, hγα₁⟩ := hγ.exists_inverse
  have hx : ∀ x, β (α₁ x) + α₁ x + α₁ x = x := hγα₁
  have hid : ∀ x, x - α₁ x = β (α₁ x) + α₁ x := fun x ↦ tsub_eq_of_eq_add (hx x).symm
  refine ⟨α₁, hα₁, fun x ↦ ?_, ?_⟩
  · calc α₁ x = α (β (α₁ x)) := (hαβ _).symm
      _ ≤ α x := hα.strictMono.monotone ((le_self_add.trans le_self_add).trans_eq (hx x))
  · rw [show (fun s ↦ s - α₁ s) = fun s ↦ β (α₁ s) + α₁ s from funext hid]
    exact (hβ.comp hα₁).add hα₁

end IsClassKInf

/-- Lemma 5.1.13: if `α ∈ K` and `β ∈ KL`, then `α ∘ β ∈ KL`. -/
theorem IsClassK.comp_isClassKL (hα : IsClassK α) {β : ℝ≥0 → ℕ → ℝ≥0} (hβ : IsClassKL β) :
    IsClassKL fun s t ↦ α (β s t) where
  isClassK t := hα.comp (hβ.isClassK t)
  antitone s := hα.strictMono.monotone.comp_antitone (hβ.antitone s)
  tendsto_zero s := by
    have h := (hα.continuous.tendsto 0).comp (hβ.tendsto_zero s)
    rwa [hα.map_zero] at h

/-- `K∞`-equivalence (§5.1): `U ∼ V` if `α₁(U(ξ)) ≤ V(ξ) ≤ α₂(U(ξ))` for all `ξ`, for some
`α₁, α₂` of class `K∞`. -/
def KInfEquiv {X : Type*} (U V : X → ℝ≥0) : Prop :=
  ∃ α₁ α₂ : ℝ≥0 → ℝ≥0, IsClassKInf α₁ ∧ IsClassKInf α₂ ∧ ∀ ξ, α₁ (U ξ) ≤ V ξ ∧ V ξ ≤ α₂ (U ξ)

/-- Lemma 5.1.4: `K∞`-equivalence is an equivalence relation. -/
theorem kInfEquiv_equivalence {X : Type*} : Equivalence (KInfEquiv (X := X)) where
  refl _ := ⟨id, id, isClassKInf_id, isClassKInf_id, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩
  symm := by
    rintro U V ⟨α₁, α₂, h₁, h₂, h⟩
    obtain ⟨β₁, hβ₁, hβ₁α, -⟩ := h₁.exists_inverse
    obtain ⟨β₂, hβ₂, hβ₂α, -⟩ := h₂.exists_inverse
    refine ⟨β₂, β₁, hβ₂, hβ₁, fun ξ ↦ ⟨?_, ?_⟩⟩
    · calc β₂ (V ξ) ≤ β₂ (α₂ (U ξ)) := hβ₂.strictMono.monotone (h ξ).2
        _ = U ξ := hβ₂α _
    · calc U ξ = β₁ (α₁ (U ξ)) := (hβ₁α _).symm
        _ ≤ β₁ (V ξ) := hβ₁.strictMono.monotone (h ξ).1
  trans := by
    rintro U V W ⟨α₁, α₂, h₁, h₂, h⟩ ⟨β₁, β₂, g₁, g₂, g⟩
    exact ⟨β₁ ∘ α₁, β₂ ∘ α₂, g₁.comp h₁, g₂.comp h₂, fun ξ ↦
      ⟨(g₁.strictMono.monotone (h ξ).1).trans (g ξ).1,
        (g ξ).2.trans (g₂.strictMono.monotone (h ξ).2)⟩⟩

/-- Lemma 5.1.5: `α₁ + α₂` and `α₁ ∨ α₂` are `K∞`-equivalent. The thesis takes `α₁, α₂` of
class `K∞`; the proof only needs their values to lie in `[0, ∞)`. -/
theorem kInfEquiv_add_max (α₁ α₂ : ℝ≥0 → ℝ≥0) :
    KInfEquiv (fun s ↦ α₁ s + α₂ s) fun s ↦ max (α₁ s) (α₂ s) := by
  refine ⟨fun s ↦ s / 2, id, isClassKInf_div_two, isClassKInf_id, fun s ↦ ⟨?_, ?_⟩⟩
  · change (α₁ s + α₂ s) / 2 ≤ max (α₁ s) (α₂ s)
    rw [div_le_iff₀ two_pos, mul_two]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  · change max (α₁ s) (α₂ s) ≤ α₁ s + α₂ s
    exact max_le (le_add_of_nonneg_right zero_le) (le_add_of_nonneg_left zero_le)

end LureStability
