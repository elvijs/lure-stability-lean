module

public import LureStability.ComparisonEstimates
public import LureStability.LinearSystem
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Input-to-state stability

Definitions 5.2.2–5.2.3 and Proposition 5.2.4 (pp. 68–69).

* Definition 5.2.2: `LinearSystem.IsISS`. A disturbance `d` is in `ℓ∞` when `t ↦ ‖d(t)‖` is
  bounded, and then `‖d‖∞ = ⨆ t, ‖d t‖₊`.
* Definition 5.2.3: `LinearSystem.IsISSLyapunov`. The decrease condition (5.2.4),
  `V(x(t + 1)) − V(x(t)) ≤ −α(‖x(t)‖) + σ(‖d(t)‖)`, is written additively, as
  `V(x(t + 1)) + α(‖x(t)‖) ≤ V(x(t)) + σ(‖d(t)‖)`.
* Proposition 5.2.4: `LinearSystem.IsISSLyapunov.isISS`. As in the thesis, the proof iterates
  `V(x(t + 1)) ≤ ρ(V(x(t))) ∨ γ(‖d‖∞)`, which comes from Lemmas 5.1.6 and 5.1.7, and
  `(s, t) ↦ ρᵗ(s)` is of class `KL` (`isClassKL_iterate`).

Comparison functions act on `[0, ∞) = ℝ≥0`, so norms enter them as `‖·‖₊`.
-/

@[expose] public section

open Filter Topology
open scoped NNReal

namespace LureStability

/-- `ρ ≤ id` when `ρ < id` on `(0, ∞)`. -/
theorem IsClassK.le_self_of_lt {ρ : ℝ≥0 → ℝ≥0} (hρ : IsClassK ρ)
    (hρid : ∀ s, 0 < s → ρ s < s) (s : ℝ≥0) : ρ s ≤ s := by
  rcases eq_zero_or_pos s with rfl | h
  · rw [hρ.map_zero]
  · exact (hρid s h).le

/-- `β(α(s), t)` is of class `KL` when `β` is of class `KL` and `α` of class `K`. -/
theorem IsClassKL.comp_isClassK {β : ℝ≥0 → ℕ → ℝ≥0} (hβ : IsClassKL β) {α : ℝ≥0 → ℝ≥0}
    (hα : IsClassK α) : IsClassKL fun s t ↦ β (α s) t where
  isClassK t := (hβ.isClassK t).comp hα
  antitone s := hβ.antitone (α s)
  tendsto_zero s := hβ.tendsto_zero (α s)

/-- The iterates of `ρ ∈ K∞` with `ρ < id` on `(0, ∞)` form a `KL` function `(s, t) ↦ ρᵗ(s)`, as
in the proof of Proposition 5.2.4. -/
theorem isClassKL_iterate {ρ : ℝ≥0 → ℝ≥0} (hρ : IsClassKInf ρ) (hρid : ∀ s, 0 < s → ρ s < s) :
    IsClassKL fun s t ↦ ρ^[t] s := by
  have hK (t : ℕ) : IsClassK fun s ↦ ρ^[t] s := by
    induction t with
    | zero => exact isClassKInf_id.toIsClassK
    | succ t ih =>
      rw [Function.iterate_succ']
      exact hρ.toIsClassK.comp ih
  have hanti (s : ℝ≥0) : Antitone fun t ↦ ρ^[t] s := antitone_nat_of_succ_le fun t ↦ by
    rw [Function.iterate_succ_apply']
    exact hρ.toIsClassK.le_self_of_lt hρid _
  refine ⟨hK, hanti, fun s ↦ ?_⟩
  -- The limit `L` of the decreasing sequence `ρᵗ(s)` is a fixed point of `ρ`, so `L = 0`.
  have hlim := tendsto_atTop_ciInf (hanti s) (OrderBot.bddBelow _)
  obtain ⟨L, hL⟩ : ∃ L, L = ⨅ t, ρ^[t] s := ⟨_, rfl⟩
  rw [← hL] at hlim
  have h1 : Tendsto (fun t ↦ ρ (ρ^[t] s)) atTop (𝓝 (ρ L)) :=
    (hρ.continuous.tendsto L).comp hlim
  have h2 : Tendsto (fun t ↦ ρ (ρ^[t] s)) atTop (𝓝 L) := by
    simpa only [Function.comp_def, Function.iterate_succ_apply'] using
      hlim.comp (tendsto_add_atTop_nat 1)
  obtain rfl : L = 0 := by
    by_contra h
    exact (hρid L (pos_iff_ne_zero.2 h)).ne (tendsto_nhds_unique h1 h2)
  exact hlim

namespace LinearSystem

variable {𝕜 : Type*} [RCLike 𝕜] {m n p : ℕ}

/-- Definition 5.2.2: the Lur'e system `(A, B, C, D, f)` is (globally) input-to-state stable if
there are `β ∈ KL` and `γ ∈ K` with `‖x(t)‖ ≤ β(‖x(0)‖, t) + γ(‖d‖∞)` for all `t` and all
`(d, x, y) ∈ 𝔅_d(A, B, C, D, f)` with `d ∈ ℓ∞`. -/
def IsISS (S : LinearSystem 𝕜 m n p)
    (f : EuclideanSpace 𝕜 (Fin p) → EuclideanSpace 𝕜 (Fin m)) : Prop :=
  ∃ β : ℝ≥0 → ℕ → ℝ≥0, ∃ γ : ℝ≥0 → ℝ≥0, IsClassKL β ∧ IsClassK γ ∧
    ∀ d x y, (d, x, y) ∈ S.disturbedBehaviour f → BddAbove (Set.range fun t ↦ ‖d t‖₊) →
      ∀ t, ‖x t‖₊ ≤ β ‖x 0‖₊ t + γ (⨆ t, ‖d t‖₊)

/-- Definition 5.2.3: `V : 𝕜ⁿ → [0, ∞)` is an ISS-Lyapunov function for `(A, B, C, D, f)` if `V`
and `‖·‖` are `K∞`-equivalent and there are `α, σ ∈ K∞` with
`V(x(t + 1)) + α(‖x(t)‖) ≤ V(x(t)) + σ(‖d(t)‖)` for all `t` and all
`(d, x, y) ∈ 𝔅_d(A, B, C, D, f)`. -/
def IsISSLyapunov (S : LinearSystem 𝕜 m n p)
    (f : EuclideanSpace 𝕜 (Fin p) → EuclideanSpace 𝕜 (Fin m))
    (V : EuclideanSpace 𝕜 (Fin n) → ℝ≥0) : Prop :=
  KInfEquiv (fun ξ ↦ ‖ξ‖₊) V ∧ ∃ α σ : ℝ≥0 → ℝ≥0, IsClassKInf α ∧ IsClassKInf σ ∧
    ∀ d x y, (d, x, y) ∈ S.disturbedBehaviour f → ∀ t,
      V (x (t + 1)) + α ‖x t‖₊ ≤ V (x t) + σ ‖d t‖₊

/-- Proposition 5.2.4 (p. 68): a Lur'e system with an ISS-Lyapunov function is ISS. -/
theorem IsISSLyapunov.isISS {S : LinearSystem 𝕜 m n p}
    {f : EuclideanSpace 𝕜 (Fin p) → EuclideanSpace 𝕜 (Fin m)}
    {V : EuclideanSpace 𝕜 (Fin n) → ℝ≥0} (hV : S.IsISSLyapunov f V) : S.IsISS f := by
  obtain ⟨⟨α₁, α₂, hα₁, hα₂, hV₁₂⟩, α, σ, hα, hσ, hdec⟩ := hV
  obtain ⟨α₁', hα₁', hα₁'α₁, -⟩ := hα₁.exists_inverse
  obtain ⟨α₂', hα₂', hα₂'α₂, -⟩ := hα₂.exists_inverse
  -- `α(‖ξ‖) ≥ α(α₂⁻¹(V(ξ)))`. By Lemma 5.1.6, shrink `α ∘ α₂⁻¹` to `α₃` with `id − α₃ ∈ K∞`.
  obtain ⟨α₃, hα₃, hα₃α, hid⟩ := (hα.comp hα₂').exists_le_and_sub
  -- Lemma 5.1.7: `(id − α₃)(s₁) + σ(s₂) ≤ ρ(s₁) ∨ γ(s₂)` with `ρ < id` on `(0, ∞)`.
  obtain ⟨ρ, γ, hρ, hγ, hρid, hργ⟩ := hα₃.exists_sub_add_le_max hσ hid
  refine ⟨fun s t ↦ α₁' (ρ^[t] (α₂ s)), fun s ↦ α₁' (γ s),
    hα₁'.toIsClassK.comp_isClassKL ((isClassKL_iterate hρ hρid).comp_isClassK hα₂.toIsClassK),
    (hα₁'.comp hγ).toIsClassK, fun d x y hxy hd t ↦ ?_⟩
  obtain ⟨D, hD⟩ : ∃ D, D = ⨆ t, ‖d t‖₊ := ⟨_, rfl⟩
  rw [← hD]
  -- One step: `V(x(t + 1)) ≤ ρ(V(x(t))) ∨ γ(‖d‖∞)`.
  have hstep (t : ℕ) : V (x (t + 1)) ≤ max (ρ (V (x t))) (γ D) := by
    have h1 : α₃ (V (x t)) ≤ α ‖x t‖₊ := (hα₃α _).trans (hα.strictMono.monotone
      ((hα₂'.strictMono.monotone (hV₁₂ (x t)).2).trans (hα₂'α₂ _).le))
    have h2 : V (x (t + 1)) + α₃ (V (x t)) ≤ V (x t) + σ ‖d t‖₊ :=
      (add_le_add le_rfl h1).trans (hdec d x y hxy t)
    calc V (x (t + 1)) ≤ V (x t) - α₃ (V (x t)) + σ ‖d t‖₊ := by
          rw [tsub_add_eq_add_tsub (hα₃.le_self_of_sub hid _)]
          exact le_tsub_of_add_le_right h2
      _ ≤ max (ρ (V (x t))) (γ ‖d t‖₊) := hργ _ _
      _ ≤ max (ρ (V (x t))) (γ D) :=
          max_le_max le_rfl (hγ.strictMono.monotone ((le_ciSup hd t).trans_eq hD.symm))
  -- Iterating: `V(x(t)) ≤ ρᵗ(V(x(0))) ∨ γ(‖d‖∞)`.
  have hiter (t : ℕ) : V (x t) ≤ max (ρ^[t] (V (x 0))) (γ D) := by
    induction t with
    | zero => exact le_max_left _ _
    | succ t ih =>
      calc V (x (t + 1)) ≤ max (ρ (V (x t))) (γ D) := hstep t
        _ ≤ max (ρ (max (ρ^[t] (V (x 0))) (γ D))) (γ D) :=
            max_le_max (hρ.strictMono.monotone ih) le_rfl
        _ = max (ρ^[t + 1] (V (x 0))) (γ D) := by
            rw [hρ.toIsClassK.map_max, Function.iterate_succ_apply', max_assoc,
              max_eq_right (hρ.toIsClassK.le_self_of_lt hρid _)]
  -- Back to `‖x(t)‖`, through `α₁(‖ξ‖) ≤ V(ξ) ≤ α₂(‖ξ‖)`.
  calc ‖x t‖₊ = α₁' (α₁ ‖x t‖₊) := (hα₁'α₁ _).symm
    _ ≤ α₁' (V (x t)) := hα₁'.strictMono.monotone (hV₁₂ (x t)).1
    _ ≤ α₁' (max (ρ^[t] (V (x 0))) (γ D)) := hα₁'.strictMono.monotone (hiter t)
    _ = max (α₁' (ρ^[t] (V (x 0)))) (α₁' (γ D)) := hα₁'.toIsClassK.map_max _ _
    _ ≤ α₁' (ρ^[t] (α₂ ‖x 0‖₊)) + α₁' (γ D) :=
        max_le ((hα₁'.strictMono.monotone (hρ.strictMono.monotone.iterate t
          (hV₁₂ (x 0)).2)).trans le_self_add) le_add_self

end LinearSystem

end LureStability
