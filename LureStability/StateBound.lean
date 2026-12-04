module

public import LureStability.LinearSystem
public import LureStability.SchurStability
public import Mathlib.Algebra.Order.Field.GeomSum

/-!
# The state bound of Lemma 3.2.3

If the state matrix of a linear system is Schur stable, the state is at most a decaying multiple
of the initial state plus a multiple of the largest input so far. This is the estimate of
Lemma 3.2.3. The thesis derives it from stabilisability, detectability and `G ∈ H∞` through
Lemma 3.2.2, whose conclusion is the Schur stability assumed here.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace LureStability

namespace LinearSystem

variable {𝕜 : Type*} [RCLike 𝕜] {m n p : ℕ}

/-- The estimate of Lemma 3.2.3 for a Schur stable state matrix: there are `c > 0` and
`a ∈ (0, 1)` with `‖x(t)‖ ≤ c aᵗ ‖x(0)‖ + c max_{0 ≤ s ≤ t} ‖u(s)‖` along every trajectory. -/
theorem norm_state_le_of_schurStable (S : LinearSystem 𝕜 m n p) (hA : SchurStable S.A) :
    ∃ c > 0, ∃ a ∈ Set.Ioo (0 : ℝ) 1, ∀ u x y, (u, x, y) ∈ S.behaviour → ∀ t,
      ‖x t‖ ≤ c * a ^ t * ‖x 0‖ +
        c * (Finset.range (t + 1)).sup' Finset.nonempty_range_add_one (fun s ↦ ‖u s‖) := by
  obtain ⟨c₀, hc₀, a, ⟨ha0, ha1⟩, hpow⟩ := schurStable_iff_norm_pow_le.mp hA
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hq : 0 ≤ ‖S.B‖ / (1 - a) := div_nonneg (norm_nonneg _) h1a.le
  refine ⟨c₀ * (1 + ‖S.B‖ / (1 - a)), mul_pos hc₀ (add_pos_of_pos_of_nonneg one_pos hq), a,
    ⟨ha0, ha1⟩, fun u x y h t ↦ ?_⟩
  set U := (Finset.range (t + 1)).sup' Finset.nonempty_range_add_one (fun s ↦ ‖u s‖)
  have hU : ∀ s ≤ t, ‖u s‖ ≤ U := fun s hs ↦
    Finset.le_sup' (fun s ↦ ‖u s‖) (Finset.mem_range.mpr (Nat.lt_succ_of_le hs))
  have hU0 : 0 ≤ U := (norm_nonneg _).trans (hU t le_rfl)
  have hgeom : ∑ s ∈ Finset.range t, a ^ (t - 1 - s) ≤ 1 / (1 - a) := by
    rw [Finset.sum_range_reflect (fun s ↦ a ^ s) t, Finset.range_eq_Ico]
    simpa using geom_sum_Ico_le_of_lt_one (m := 0) (n := t) ha0.le ha1
  have hterm : ∀ s ∈ Finset.range t,
      ‖toEuclideanLin (S.A ^ (t - 1 - s) * S.B) (u s)‖ ≤ c₀ * ‖S.B‖ * U * a ^ (t - 1 - s) := by
    intro s hs
    calc ‖toEuclideanLin (S.A ^ (t - 1 - s) * S.B) (u s)‖
        ≤ ‖S.A ^ (t - 1 - s) * S.B‖ * ‖u s‖ := norm_toEuclideanLin_apply_le _ _
      _ ≤ ‖S.A ^ (t - 1 - s)‖ * ‖S.B‖ * ‖u s‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ c₀ * a ^ (t - 1 - s) * ‖S.B‖ * U := by
          gcongr
          · exact hpow _
          · exact hU s (Finset.mem_range.mp hs).le
      _ = c₀ * ‖S.B‖ * U * a ^ (t - 1 - s) := by ring
  have hsum : ‖∑ s ∈ Finset.range t, toEuclideanLin (S.A ^ (t - 1 - s) * S.B) (u s)‖ ≤
      c₀ * ‖S.B‖ / (1 - a) * U := by
    calc _ ≤ ∑ s ∈ Finset.range t, ‖toEuclideanLin (S.A ^ (t - 1 - s) * S.B) (u s)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ s ∈ Finset.range t, c₀ * ‖S.B‖ * U * a ^ (t - 1 - s) := Finset.sum_le_sum hterm
      _ = c₀ * ‖S.B‖ * U * ∑ s ∈ Finset.range t, a ^ (t - 1 - s) := (Finset.mul_sum ..).symm
      _ ≤ c₀ * ‖S.B‖ * U * (1 / (1 - a)) := by gcongr
      _ = c₀ * ‖S.B‖ / (1 - a) * U := by ring
  have hfree : ‖toEuclideanLin (S.A ^ t) (x 0)‖ ≤ c₀ * a ^ t * ‖x 0‖ :=
    (norm_toEuclideanLin_apply_le _ _).trans
      (mul_le_mul_of_nonneg_right (hpow t) (norm_nonneg _))
  rw [state_eq h t]
  have hX : 0 ≤ a ^ t * ‖x 0‖ := by positivity
  calc _ ≤ ‖toEuclideanLin (S.A ^ t) (x 0)‖ +
        ‖∑ s ∈ Finset.range t, toEuclideanLin (S.A ^ (t - 1 - s) * S.B) (u s)‖ := norm_add_le _ _
    _ ≤ c₀ * a ^ t * ‖x 0‖ + c₀ * ‖S.B‖ / (1 - a) * U := add_le_add hfree hsum
    _ ≤ c₀ * (1 + ‖S.B‖ / (1 - a)) * a ^ t * ‖x 0‖ + c₀ * (1 + ‖S.B‖ / (1 - a)) * U := by
        have e : c₀ * ‖S.B‖ / (1 - a) = c₀ * (‖S.B‖ / (1 - a)) := by ring
        rw [e]
        nlinarith [mul_nonneg (mul_nonneg hc₀.le hq) hX, mul_nonneg hc₀.le hU0]

end LinearSystem

end LureStability
