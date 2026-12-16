module

public import LureStability.Comparison
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.Compact

/-!
# The growth condition

Definition 5.1.10 and Lemmas 5.1.11–5.1.12 (pp. 63–65).

* Definition 5.1.10: `IsClassKInfGC`, the `K∞` functions with `α((1 + ε)x) − α(x) → ∞` as
  `x → ∞` for every `ε > 0`.
* Lemma 5.1.11: `isClassKInfGC_iff`, with the two directions `IsClassKInfGC.exists_add_le` and
  `isClassKInfGC_of_exists_add_le`. The thesis writes the inequality as
  `α(x − y) ≤ α((1 + ε)x) − η(y)`. Here it reads `α(x − y) + η(y) ≤ α((1 + ε)x)`, which says the
  same over `ℝ` and avoids truncated subtraction in `ℝ≥0`.
* Lemma 5.1.12: `IsClassKInf.exists_sqrt_mul_add_le`, via `IsClassKInf.isClassKInfGC_sqrt_mul`.

The "only if" part of Lemma 5.1.11 uses the thesis's `η(y) := inf_{x ≥ y} α((1 + ε)x) − α(x − y)`,
written here as `gcEta α ε y = ⨅ x, gcGap α ε y x`. For `y ≤ Y`, (GC) confines the infimum to a
compact interval `[0, M]` with `M` depending only on `Y`. So near each point `η` is an infimum over
a fixed compact set, and `IsCompact.continuous_sInf` gives continuity in place of the thesis's
argument with sequences.
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal

namespace LureStability

/-- Definition 5.1.10: `α ∈ K∞` satisfies the growth condition (GC) if
`α((1 + ε)x) − α(x) → ∞` as `x → ∞`, for every `ε > 0`. These functions form `K∞^GC`. The
difference is taken in `ℝ≥0`, where it is the real difference because `α` is increasing. -/
structure IsClassKInfGC (α : ℝ≥0 → ℝ≥0) : Prop extends IsClassKInf α where
  growth : ∀ ε : ℝ≥0, 0 < ε → Tendsto (fun x ↦ α ((1 + ε) * x) - α x) atTop atTop

variable {α : ℝ≥0 → ℝ≥0} {ε : ℝ≥0}

/-- `z ≤ (1 + ε)z`. -/
theorem self_le_one_add_mul (ε z : ℝ≥0) : z ≤ (1 + ε) * z :=
  le_mul_of_one_le_left zero_le le_self_add

/-- `α((1 + ε)(y + x)) − α(x)`, the thesis's `g(y + x, y)` in the proof of Lemma 5.1.11. -/
def gcGap (α : ℝ≥0 → ℝ≥0) (ε y x : ℝ≥0) : ℝ≥0 :=
  α ((1 + ε) * (y + x)) - α x

/-- The thesis's `η(y) = inf_{x ≥ 0} g(y + x, y)` in the proof of Lemma 5.1.11. -/
noncomputable def gcEta (α : ℝ≥0 → ℝ≥0) (ε y : ℝ≥0) : ℝ≥0 :=
  ⨅ x, gcGap α ε y x

/-- `η(y) ≤ g(y + x, y)`. -/
theorem gcEta_le (y x : ℝ≥0) : gcEta α ε y ≤ gcGap α ε y x :=
  ciInf_le (OrderBot.bddBelow _) x

/-- `g` is jointly continuous. -/
theorem continuous_gcGap (hα : Continuous α) :
    Continuous fun p : ℝ≥0 × ℝ≥0 ↦ gcGap α ε p.1 p.2 := by
  unfold gcGap
  fun_prop

/-- `η(0) = 0`. -/
theorem gcEta_zero (hα : IsClassKInf α) : gcEta α ε 0 = 0 :=
  le_antisymm ((gcEta_le 0 0).trans (by simp [gcGap, hα.map_zero])) zero_le

/-- The inequality of Lemma 5.1.11 for `η`: `α(x − y) + η(y) ≤ α((1 + ε)x)` when `y ≤ x`. -/
theorem add_gcEta_le (hα : IsClassKInf α) {x y : ℝ≥0} (hyx : y ≤ x) :
    α (x - y) + gcEta α ε y ≤ α ((1 + ε) * x) := by
  obtain ⟨t, rfl⟩ : ∃ t, x = y + t := ⟨x - y, (add_tsub_cancel_of_le hyx).symm⟩
  rw [add_tsub_cancel_left]
  calc α t + gcEta α ε y ≤ α t + gcGap α ε y t := add_le_add le_rfl (gcEta_le y t)
    _ = α ((1 + ε) * (y + t)) :=
      add_tsub_cancel_of_le (hα.strictMono.monotone (le_add_self.trans (self_le_one_add_mul ε _)))

namespace IsClassKInfGC

/-- Under (GC), `g(y + x, y) ≥ g(y, y)` for `y ≤ Y` and `x ≥ M`, where `M` depends only on `Y`. -/
theorem exists_gcGap_ge (hα : IsClassKInfGC α) (hε : 0 < ε) (Y : ℝ≥0) :
    ∃ M, ∀ y ≤ Y, ∀ x, M ≤ x → gcGap α ε y 0 ≤ gcGap α ε y x := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((hα.growth ε hε).eventually_ge_atTop (α ((1 + ε) * Y)))
  refine ⟨M, fun y hy x hx ↦ ?_⟩
  have hmono := hα.strictMono.monotone
  calc gcGap α ε y 0 = α ((1 + ε) * y) := by simp [gcGap, hα.map_zero]
    _ ≤ α ((1 + ε) * Y) := hmono (mul_le_mul_of_nonneg_left hy zero_le)
    _ ≤ α ((1 + ε) * x) - α x := hM x hx
    _ ≤ gcGap α ε y x :=
      tsub_le_tsub_right (hmono (mul_le_mul_of_nonneg_left le_add_self zero_le)) _

/-- Under (GC), the infimum defining `η(y)` is attained. -/
theorem exists_gcEta_eq (hα : IsClassKInfGC α) (hε : 0 < ε) (y : ℝ≥0) :
    ∃ x, gcEta α ε y = gcGap α ε y x := by
  obtain ⟨M, hM⟩ := hα.exists_gcGap_ge hε y
  have hc : Continuous (gcGap α ε y) :=
    (continuous_gcGap hα.continuous).comp (Continuous.prodMk_right y)
  obtain ⟨x, -, hmin⟩ := (isCompact_Icc (a := 0) (b := M)).exists_isMinOn
    (nonempty_Icc.2 zero_le) hc.continuousOn
  refine ⟨x, le_antisymm (gcEta_le y x) (le_ciInf fun x' ↦ ?_)⟩
  rcases le_total x' M with h | h
  · exact isMinOn_iff.1 hmin x' ⟨zero_le, h⟩
  · exact (isMinOn_iff.1 hmin 0 ⟨le_rfl, zero_le⟩).trans (hM y le_rfl x' h)

/-- Under (GC), `η` is continuous. -/
theorem continuous_gcEta (hα : IsClassKInfGC α) (hε : 0 < ε) : Continuous (gcEta α ε) := by
  refine continuous_iff_continuousAt.2 fun y₀ ↦ ?_
  obtain ⟨M, hM⟩ := hα.exists_gcGap_ge hε (y₀ + 1)
  refine ((isCompact_Icc (a := 0) (b := M)).continuous_sInf (f := gcGap α ε)
    (continuous_gcGap hα.continuous)).continuousAt.congr ?_
  filter_upwards [Iio_mem_nhds (lt_add_one y₀)] with y hy
  unfold gcEta
  refine le_antisymm (le_ciInf fun x ↦ ?_) (le_csInf ((nonempty_Icc.2 zero_le).image _) ?_)
  · rcases le_total x M with h | h
    · exact csInf_le (OrderBot.bddBelow _) (mem_image_of_mem _ ⟨zero_le, h⟩)
    · calc sInf (gcGap α ε y '' Icc 0 M) ≤ gcGap α ε y 0 :=
          csInf_le (OrderBot.bddBelow _) (mem_image_of_mem _ ⟨le_rfl, zero_le⟩)
        _ ≤ gcGap α ε y x := hM y (mem_Iio.1 hy).le x h
  · rintro _ ⟨x, -, rfl⟩
    exact ciInf_le (OrderBot.bddBelow _) x

/-- Under (GC), `η` is strictly increasing. -/
theorem strictMono_gcEta (hα : IsClassKInfGC α) (hε : 0 < ε) : StrictMono (gcEta α ε) := by
  intro y y' hyy'
  obtain ⟨δ, rfl⟩ : ∃ δ, y' = y + δ := ⟨y' - y, (add_tsub_cancel_of_le hyy'.le).symm⟩
  have hδ : 0 < δ := by simpa using hyy'
  obtain ⟨x, hx⟩ := hα.exists_gcEta_eq hε (y + δ)
  -- `η(y + δ) = g(y + δ + x, y) + (α(δ + x) − α(x))`, and `g(y + δ + x, y) ≥ η(y)`.
  calc gcEta α ε y ≤ gcGap α ε y (δ + x) := gcEta_le y (δ + x)
    _ < gcEta α ε (y + δ) := by
      rw [hx]
      simp only [gcGap, add_assoc]
      exact tsub_lt_tsub_left_of_le
        (hα.strictMono.monotone (le_add_self.trans (self_le_one_add_mul ε _)))
        (hα.strictMono (lt_add_of_pos_left x hδ))

/-- Under (GC), `η(y) → ∞` as `y → ∞`. -/
theorem tendsto_gcEta (hα : IsClassKInfGC α) (hε : 0 < ε) : Tendsto (gcEta α ε) atTop atTop := by
  refine tendsto_atTop.2 fun b ↦ ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hα.growth ε hε).eventually_ge_atTop b)
  refine eventually_atTop.2 ⟨N, fun y hy ↦ le_ciInf fun x ↦ ?_⟩
  -- `g(y + x, y) ≥ α((1 + ε)(y + x)) − α(y + x)`, and `y + x ≥ N`.
  exact (hN (y + x) (hy.trans le_self_add)).trans
    (tsub_le_tsub_left (hα.strictMono.monotone le_add_self) _)

/-- Lemma 5.1.11, "only if" (pp. 63–65): under (GC), every `ε > 0` has an `η ∈ K∞` with
`α(x − y) + η(y) ≤ α((1 + ε)x)` for `x ≥ y ≥ 0`. -/
theorem exists_add_le (hα : IsClassKInfGC α) (hε : 0 < ε) :
    ∃ η, IsClassKInf η ∧ ∀ x y, y ≤ x → α (x - y) + η y ≤ α ((1 + ε) * x) :=
  ⟨gcEta α ε,
    { continuous := hα.continuous_gcEta hε
      strictMono := hα.strictMono_gcEta hε
      map_zero := gcEta_zero hα.toIsClassKInf
      tendsto_atTop := hα.tendsto_gcEta hε },
    fun _ _ h ↦ add_gcEta_le hα.toIsClassKInf h⟩

end IsClassKInfGC

/-- Lemma 5.1.11, "if" (p. 63). -/
theorem isClassKInfGC_of_exists_add_le (hα : IsClassKInf α)
    (h : ∀ ε : ℝ≥0, 0 < ε → ∃ η, IsClassKInf η ∧
      ∀ x y, y ≤ x → α (x - y) + η y ≤ α ((1 + ε) * x)) :
    IsClassKInfGC α where
  toIsClassKInf := hα
  growth ε hε := by
    obtain ⟨η, hη, hηα⟩ := h (ε / 2) (half_pos hε)
    refine tendsto_atTop.2 fun b ↦ ?_
    obtain ⟨y, hy⟩ := (hη.tendsto_atTop.eventually_ge_atTop b).exists
    -- For large `x`, `(1 + ε/2)(x + y) ≤ (1 + ε)x`, so `α(x) + η(y) ≤ α((1 + ε)x)`.
    filter_upwards [(tendsto_id.const_mul_atTop (half_pos hε)).eventually_ge_atTop
      ((1 + ε / 2) * y)] with x hx
    change (1 + ε / 2) * y ≤ ε / 2 * x at hx
    have hle : (1 + ε / 2) * (x + y) ≤ (1 + ε) * x := by
      rw [← NNReal.coe_le_coe] at hx ⊢
      push_cast at hx ⊢
      linarith
    have hαx := (hηα (x + y) y le_add_self).trans (hα.strictMono.monotone hle)
    rw [add_tsub_cancel_right] at hαx
    exact hy.trans (le_tsub_of_add_le_left hαx)

/-- Lemma 5.1.11 (p. 63): `α ∈ K∞` satisfies (GC) if and only if every `ε > 0` has an `η ∈ K∞`
with `α(x − y) + η(y) ≤ α((1 + ε)x)` for `x ≥ y ≥ 0`. -/
theorem isClassKInfGC_iff (hα : IsClassKInf α) :
    IsClassKInfGC α ↔ ∀ ε : ℝ≥0, 0 < ε → ∃ η, IsClassKInf η ∧
      ∀ x y, y ≤ x → α (x - y) + η y ≤ α ((1 + ε) * x) :=
  ⟨fun h _ hε ↦ h.exists_add_le hε, isClassKInfGC_of_exists_add_le hα⟩

/-- `√·` is of class `K∞`. -/
theorem isClassKInf_sqrt : IsClassKInf NNReal.sqrt where
  continuous := NNReal.continuous_sqrt
  strictMono := NNReal.sqrt.strictMono
  map_zero := NNReal.sqrt_zero
  tendsto_atTop := NNReal.sqrt.tendsto_atTop

namespace IsClassKInf

/-- The step of Lemma 5.1.12 that the thesis leaves to the reader: `α̃(s) := √s α(√s)` is in
`K∞^GC`, because `α̃((1 + ε)s) ≥ √(1 + ε) α̃(s)`. -/
theorem isClassKInfGC_sqrt_mul (hα : IsClassKInf α) :
    IsClassKInfGC fun s ↦ NNReal.sqrt s * α (NNReal.sqrt s) where
  toIsClassKInf := isClassKInf_sqrt.mul (hα.comp isClassKInf_sqrt)
  growth ε hε := by
    have hc : 1 < NNReal.sqrt (1 + ε) :=
      calc 1 = NNReal.sqrt 1 := NNReal.sqrt_one.symm
        _ < NNReal.sqrt (1 + ε) := NNReal.sqrt_lt_sqrt.2 (lt_add_of_pos_right 1 hε)
    refine tendsto_atTop_mono (fun s ↦ ?_)
      ((isClassKInf_sqrt.mul (hα.comp isClassKInf_sqrt)).tendsto_atTop.const_mul_atTop
        (tsub_pos_of_lt hc))
    change (NNReal.sqrt (1 + ε) - 1) * (NNReal.sqrt s * α (NNReal.sqrt s)) ≤
      NNReal.sqrt ((1 + ε) * s) * α (NNReal.sqrt ((1 + ε) * s)) -
        NNReal.sqrt s * α (NNReal.sqrt s)
    rw [tsub_mul, one_mul, NNReal.sqrt_mul, mul_assoc]
    exact tsub_le_tsub_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (hα.strictMono.monotone (le_mul_of_one_le_left zero_le hc.le)) zero_le) zero_le) _

/-- Lemma 5.1.12 (p. 65): for `α ∈ K∞` and `α̃(s) := √s α(√s)`, every `ε > 0` has an `η ∈ K∞`
with `α̃(s₁ − s₂) + η(s₂) ≤ α̃((1 + ε)s₁)` for `s₁ ≥ s₂ ≥ 0`. -/
theorem exists_sqrt_mul_add_le (hα : IsClassKInf α) (hε : 0 < ε) :
    ∃ η, IsClassKInf η ∧ ∀ s₁ s₂, s₂ ≤ s₁ →
      NNReal.sqrt (s₁ - s₂) * α (NNReal.sqrt (s₁ - s₂)) + η s₂ ≤
        NNReal.sqrt ((1 + ε) * s₁) * α (NNReal.sqrt ((1 + ε) * s₁)) :=
  hα.isClassKInfGC_sqrt_mul.exists_add_le hε

end IsClassKInf

end LureStability
