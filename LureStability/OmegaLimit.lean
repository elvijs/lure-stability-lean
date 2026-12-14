module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Sequences

/-!
# The ω-limit set of a sequence

Definition 2.4.1 and Lemma 2.4.2 (pp. 27–28). The ω-limit set of `v : ℕ → E` collects the limits
of `v` along sequences of times tending to infinity. For a bounded `v` in a proper space, such as
`𝕜^m`, it is nonempty and `v(t)` approaches it. The thesis's `dist(ξ, S)` is Mathlib's
`Metric.infDist ξ S`.
-/

@[expose] public section

open Filter Topology

namespace LureStability

variable {E : Type*}

/-- The ω-limit set of a sequence (Definition 2.4.1): the limits of `v` along sequences of times
tending to infinity. -/
def omegaLimitSet [TopologicalSpace E] (v : ℕ → E) : Set E :=
  {ξ | ∃ t : ℕ → ℕ, Tendsto t atTop atTop ∧ Tendsto (v ∘ t) atTop (𝓝 ξ)}

/-- Lemma 2.4.2: a bounded sequence in a proper metric space has a nonempty ω-limit set, and
`dist(v(t), Ω_v) → 0`. Both parts use the Bolzano–Weierstrass theorem, as in the thesis. -/
theorem nonempty_omegaLimitSet_and_tendsto_infDist [PseudoMetricSpace E] [ProperSpace E]
    {v : ℕ → E} (hv : Bornology.IsBounded (Set.range v)) :
    (omegaLimitSet v).Nonempty ∧
      Tendsto (fun t ↦ Metric.infDist (v t) (omegaLimitSet v)) atTop (𝓝 0) := by
  -- Along any subsequence of times, a further subsequence of `v` converges into `Ω_v`.
  have hsub : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ξ ∈ omegaLimitSet v, ∃ ψ : ℕ → ℕ,
      StrictMono ψ ∧ Tendsto (v ∘ φ ∘ ψ) atTop (𝓝 ξ) := by
    intro φ hφ
    obtain ⟨ξ, -, ψ, hψ, hlim⟩ :=
      tendsto_subseq_of_bounded (x := v ∘ φ) hv fun n ↦ Set.mem_range_self (φ n)
    exact ⟨ξ, ⟨φ ∘ ψ, (hφ.comp hψ).tendsto_atTop, hlim⟩, ψ, hψ, hlim⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨ξ, hξ, -⟩ := hsub id strictMono_id
    exact ⟨ξ, hξ⟩
  · refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun _ ↦
      ha.trans_le Metric.infDist_nonneg, fun ε hε ↦ ?_⟩
    -- Otherwise `v` stays `ε` away from `Ω_v` along a subsequence, which has a limit in `Ω_v`.
    by_contra hcon
    rw [not_eventually] at hcon
    obtain ⟨φ, hφ, hfar⟩ := extraction_of_frequently_atTop hcon
    obtain ⟨ξ, hξ, ψ, -, hlim⟩ := hsub φ hφ
    obtain ⟨i, hi⟩ := ((Metric.tendsto_nhds.mp hlim) ε hε).exists
    exact hfar (ψ i) ((Metric.infDist_le_dist_of_mem hξ).trans_lt hi)

end LureStability
