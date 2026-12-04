module

public import LureStability.Lyapunov
public import LureStability.Stabilizability

/-!
# Output injection

Lemma 2.3.1 (p. 26): for a detectable system there are a positive definite `P` and a `δ > 0`
such that `V(ξ) := ⟨Pξ, ξ⟩` satisfies `V(x(t+1)) − V(x(t)) ≤ −δ‖x(t)‖² + ‖y(t)‖² + ‖u(t)‖²` along
every trajectory. In Mathlib's notation, `V(ξ) = Re ⟪ξ, P ξ⟫`.

The proof follows the thesis. An output injection `H` makes `F := A + HC` Schur stable, and `Q`
solves `F* Q F − Q = −I`. Along a trajectory, `x(t+1) = F x(t) + w(t)` with
`w(t) := (B + HD) u(t) − H y(t)`. So `V_Q(ξ) := Re ⟪ξ, Q ξ⟫` drops by `‖x(t)‖²`, up to terms in
`w(t)` that Cauchy–Schwarz and Young's inequality bound by `‖x(t)‖² / 2` and a multiple of
`‖w(t)‖²` (`re_inner_step_le`). Dividing `Q` by a large enough constant gives `P`.
-/

@[expose] public section

open Matrix RCLike
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

namespace LureStability

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- One perturbed step of the form `V_Q(ξ) := Re ⟪ξ, Q ξ⟫` of a solution `Q` of
`F* Q F − Q = −I`: `V_Q(Fξ + w) − V_Q(ξ) ≤ −‖ξ‖²/2 + (2‖Q‖²‖F‖² + ‖Q‖) ‖w‖²`. -/
theorem re_inner_step_le {F Q : Matrix (Fin n) (Fin n) 𝕜} (hFQF : Fᴴ * Q * F - Q = -1)
    (ξ w : EuclideanSpace 𝕜 (Fin n)) :
    re ⟪toEuclideanLin F ξ + w, toEuclideanLin Q (toEuclideanLin F ξ + w)⟫_𝕜 -
        re ⟪ξ, toEuclideanLin Q ξ⟫_𝕜 ≤
      -(‖ξ‖ ^ 2 / 2) + (2 * ‖Q‖ ^ 2 * ‖F‖ ^ 2 + ‖Q‖) * ‖w‖ ^ 2 := by
  -- The Lyapunov equation turns the `F`-part into `V_Q(ξ) − ‖ξ‖²`.
  have hquad : ⟪toEuclideanLin F ξ, toEuclideanLin Q (toEuclideanLin F ξ)⟫_𝕜 =
      ⟪ξ, toEuclideanLin Q ξ⟫_𝕜 - ⟪ξ, ξ⟫_𝕜 := by
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint]
    have h : toEuclideanLin Fᴴ (toEuclideanLin Q (toEuclideanLin F ξ)) =
        toEuclideanLin (Fᴴ * Q * F) ξ := by
      simp only [toLpLin_mul_same, LinearMap.comp_apply]
    rw [h, show Fᴴ * Q * F = Q - 1 by rw [sub_eq_iff_eq_add] at hFQF; rw [hFQF]; abel]
    simp only [map_sub, toLpLin_one, LinearMap.sub_apply, LinearMap.id_apply, inner_sub_right]
  have hdiff : re ⟪toEuclideanLin F ξ + w, toEuclideanLin Q (toEuclideanLin F ξ + w)⟫_𝕜 -
        re ⟪ξ, toEuclideanLin Q ξ⟫_𝕜 =
      -‖ξ‖ ^ 2 + re ⟪toEuclideanLin F ξ, toEuclideanLin Q w⟫_𝕜 +
        re ⟪w, toEuclideanLin Q (toEuclideanLin F ξ)⟫_𝕜 + re ⟪w, toEuclideanLin Q w⟫_𝕜 := by
    rw [map_add (toEuclideanLin Q), inner_add_left, inner_add_right, inner_add_right, hquad]
    simp only [map_add, map_sub, inner_self_eq_norm_sq]
    ring
  -- Cauchy–Schwarz for the terms in `w`, then Young's inequality for the cross terms.
  have hFξ := norm_toEuclideanLin_apply_le F ξ
  have hQw := norm_toEuclideanLin_apply_le Q w
  have hQFξ := norm_toEuclideanLin_apply_le Q (toEuclideanLin F ξ)
  have h1 : re ⟪toEuclideanLin F ξ, toEuclideanLin Q w⟫_𝕜 ≤ ‖Q‖ * ‖F‖ * ‖ξ‖ * ‖w‖ :=
    calc _ ≤ ‖toEuclideanLin F ξ‖ * ‖toEuclideanLin Q w‖ := re_inner_le_norm _ _
      _ ≤ (‖F‖ * ‖ξ‖) * (‖Q‖ * ‖w‖) := mul_le_mul hFξ hQw (norm_nonneg _) (by positivity)
      _ = ‖Q‖ * ‖F‖ * ‖ξ‖ * ‖w‖ := by ring
  have h2 : re ⟪w, toEuclideanLin Q (toEuclideanLin F ξ)⟫_𝕜 ≤ ‖Q‖ * ‖F‖ * ‖ξ‖ * ‖w‖ :=
    calc _ ≤ ‖w‖ * ‖toEuclideanLin Q (toEuclideanLin F ξ)‖ := re_inner_le_norm _ _
      _ ≤ ‖w‖ * (‖Q‖ * (‖F‖ * ‖ξ‖)) :=
          mul_le_mul_of_nonneg_left (hQFξ.trans (mul_le_mul_of_nonneg_left hFξ (norm_nonneg Q)))
            (norm_nonneg w)
      _ = ‖Q‖ * ‖F‖ * ‖ξ‖ * ‖w‖ := by ring
  have h3 : re ⟪w, toEuclideanLin Q w⟫_𝕜 ≤ ‖Q‖ * ‖w‖ ^ 2 :=
    calc _ ≤ ‖w‖ * ‖toEuclideanLin Q w‖ := re_inner_le_norm _ _
      _ ≤ ‖w‖ * (‖Q‖ * ‖w‖) := mul_le_mul_of_nonneg_left hQw (norm_nonneg w)
      _ = ‖Q‖ * ‖w‖ ^ 2 := by ring
  have hyoung := sq_nonneg (‖ξ‖ - 2 * (‖Q‖ * ‖F‖) * ‖w‖)
  rw [hdiff]
  linarith

namespace LinearSystem

variable {m p : ℕ}

/-- Lemma 2.3.1: a detectable system has a positive definite `P` and a `δ > 0` with
`V(x(t+1)) − V(x(t)) ≤ −δ‖x(t)‖² + ‖y(t)‖² + ‖u(t)‖²` along every trajectory, where
`V(ξ) := Re ⟪ξ, P ξ⟫` is the thesis's `⟨Pξ, ξ⟩`. -/
theorem exists_lyapunov_of_detectable (S : LinearSystem 𝕜 m n p) (hS : S.Detectable) :
    ∃ P : Matrix (Fin n) (Fin n) 𝕜, P.PosDef ∧ ∃ δ > 0, ∀ u x y, (u, x, y) ∈ S.behaviour → ∀ t,
      re ⟪x (t + 1), toEuclideanLin P (x (t + 1))⟫_𝕜 - re ⟪x t, toEuclideanLin P (x t)⟫_𝕜 ≤
        -δ * ‖x t‖ ^ 2 + ‖y t‖ ^ 2 + ‖u t‖ ^ 2 := by
  obtain ⟨H, hH⟩ := detectable_iff.mp hS
  obtain ⟨Q, hQ, hlyap, hle⟩ := exists_lyapunov_of_schurStable hH
  -- The constant `K` of `re_inner_step_le`, and the factor `c` by which `Q` is divided.
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 * ‖Q‖ ^ 2 * ‖S.A + H * S.C‖ ^ 2 + ‖Q‖ := ⟨_, rfl⟩
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = 2 * K * (‖H‖ ^ 2 + ‖S.B + H * S.D‖ ^ 2) + 1 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hc : 0 < c := by rw [hc_def]; positivity
  refine ⟨((c⁻¹ : ℝ) : 𝕜) • Q,
    (posDef_of_norm_sq_le hQ hle).smul (ofReal_pos.mpr (inv_pos.mpr hc)), 1 / (2 * c),
    by positivity, fun u x y hb t ↦ ?_⟩
  obtain ⟨hx, hy⟩ := mem_behaviour.mp hb t
  -- Output injection: `x(t+1) = (A + HC) x(t) + w` with `w := (B + HD) u(t) − H y(t)`.
  obtain ⟨w, hw⟩ : ∃ w, w = toEuclideanLin (S.B + H * S.D) (u t) - toEuclideanLin H (y t) :=
    ⟨_, rfl⟩
  have hstep : x (t + 1) = toEuclideanLin (S.A + H * S.C) (x t) + w := by
    rw [hx, hw, hy]
    simp only [map_add, LinearMap.add_apply, toLpLin_mul_same, LinearMap.comp_apply]
    abel
  have hw_le : ‖w‖ ≤ ‖S.B + H * S.D‖ * ‖u t‖ + ‖H‖ * ‖y t‖ := by
    rw [hw]
    exact (norm_sub_le _ _).trans
      (add_le_add (norm_toEuclideanLin_apply_le _ _) (norm_toEuclideanLin_apply_le _ _))
  have hw_sq := pow_le_pow_left₀ (norm_nonneg w) hw_le 2
  have hVQ : re ⟪x (t + 1), toEuclideanLin Q (x (t + 1))⟫_𝕜 -
        re ⟪x t, toEuclideanLin Q (x t)⟫_𝕜 ≤
      -(‖x t‖ ^ 2 / 2) + c * ‖y t‖ ^ 2 + c * ‖u t‖ ^ 2 := by
    rw [hstep]
    refine (re_inner_step_le hlyap (x t) w).trans ?_
    rw [← hK]
    have hKw : K * ‖w‖ ^ 2 ≤
        K * (2 * ‖S.B + H * S.D‖ ^ 2 * ‖u t‖ ^ 2 + 2 * ‖H‖ ^ 2 * ‖y t‖ ^ 2) := by
      refine mul_le_mul_of_nonneg_left (hw_sq.trans ?_) hK0
      linarith [sq_nonneg (‖S.B + H * S.D‖ * ‖u t‖ - ‖H‖ * ‖y t‖)]
    have := mul_nonneg (mul_nonneg hK0 (sq_nonneg ‖S.B + H * S.D‖)) (sq_nonneg ‖y t‖)
    have := mul_nonneg (mul_nonneg hK0 (sq_nonneg ‖H‖)) (sq_nonneg ‖u t‖)
    rw [hc_def]
    linarith [sq_nonneg ‖u t‖, sq_nonneg ‖y t‖]
  -- `V_P` is `V_Q / c`.
  have hP : ∀ ζ, re ⟪ζ, toEuclideanLin (((c⁻¹ : ℝ) : 𝕜) • Q) ζ⟫_𝕜 =
      c⁻¹ * re ⟪ζ, toEuclideanLin Q ζ⟫_𝕜 := fun ζ ↦ by
    rw [map_smul, LinearMap.smul_apply, inner_smul_right, re_ofReal_mul]
  rw [hP, hP, ← mul_sub]
  calc c⁻¹ * (re ⟪x (t + 1), toEuclideanLin Q (x (t + 1))⟫_𝕜 -
        re ⟪x t, toEuclideanLin Q (x t)⟫_𝕜)
      ≤ c⁻¹ * (-(‖x t‖ ^ 2 / 2) + c * ‖y t‖ ^ 2 + c * ‖u t‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hVQ (inv_nonneg.mpr hc.le)
    _ = -(1 / (2 * c)) * ‖x t‖ ^ 2 + ‖y t‖ ^ 2 + ‖u t‖ ^ 2 := by
        field_simp

end LinearSystem

end LureStability
