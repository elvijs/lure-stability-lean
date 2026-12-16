module

public import LureStability.Certificate
public import LureStability.QuadraticForm
public import LureStability.StateBound

/-!
# Proposition 4.2.1 from the certificate

* Proposition 4.2.1 (a) (pp. 43–44): `proposition421a`.

The proof follows the thesis:

1. Along a trajectory, `V(x(t))` does not increase.
2. With `ker P ⊆ ker C` this bounds `‖Cx(t)‖` by `‖x(0)‖` (`exists_norm_sq_le_of_ker_le`).
3. The output equation of the loop-shifted system and `‖D^K‖ < 1/r` then bound `‖y(t)‖`.
4. The state bound for the Schur stable `A_K` (Lemma 3.2.3) bounds `‖x(t)‖`.
-/

@[expose] public section

open Filter Matrix RCLike Topology
open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

namespace LureStability

variable {𝕜 : Type*} [RCLike 𝕜] {m n p : ℕ}

/-- `⟨Pξ, ξ⟩ ≤ ‖P‖ ‖ξ‖²`. -/
theorem re_inner_le_norm_mul_sq (P : Matrix (Fin n) (Fin n) 𝕜) (ξ : EuclideanSpace 𝕜 (Fin n)) :
    re ⟪ξ, toEuclideanLin P ξ⟫_𝕜 ≤ ‖P‖ * ‖ξ‖ ^ 2 :=
  calc re ⟪ξ, toEuclideanLin P ξ⟫_𝕜 ≤ ‖⟪ξ, toEuclideanLin P ξ⟫_𝕜‖ := re_le_norm _
    _ ≤ ‖ξ‖ * ‖toEuclideanLin P ξ‖ := norm_inner_le_norm _ _
    _ ≤ ‖ξ‖ * (‖P‖ * ‖ξ‖) :=
        mul_le_mul_of_nonneg_left (norm_toEuclideanLin_apply_le P ξ) (norm_nonneg ξ)
    _ = ‖P‖ * ‖ξ‖ ^ 2 := by ring

/-- For positive semi-definite `P` with `ker P ⊆ ker C`, some `M ≥ 0` has `‖Cξ‖² ≤ M⟨Pξ, ξ⟩`.
This is the step `CΠ = C` in the proof of Proposition 4.2.1 (a). -/
theorem exists_norm_sq_le_of_ker_le {P : Matrix (Fin n) (Fin n) 𝕜} (hP : P.PosSemidef)
    (C : Matrix (Fin p) (Fin n) 𝕜)
    (hker : LinearMap.ker (toEuclideanLin P) ≤ LinearMap.ker (toEuclideanLin C)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ, ‖toEuclideanLin C ξ‖ ^ 2 ≤ M * re ⟪ξ, toEuclideanLin P ξ⟫_𝕜 := by
  obtain ⟨Pr, hidem, hkerPr, c, hc, hcV⟩ := exists_projection_of_posSemidef hP
  refine ⟨‖C‖ ^ 2 / c, by positivity, fun ξ ↦ ?_⟩
  -- `ξ − Πξ ∈ ker Π ⊆ ker C`, so `Cξ = CΠξ`.
  have hξ : toEuclideanLin C ξ = toEuclideanLin C (Pr ξ) := by
    have h : ξ - Pr ξ ∈ LinearMap.ker Pr := by
      rw [LinearMap.mem_ker, map_sub, ← mul_apply_eq_comp, hidem.eq, sub_self]
    rw [hkerPr] at h
    have h' := hker h
    rwa [LinearMap.mem_ker, map_sub, sub_eq_zero] at h'
  rw [hξ, div_mul_eq_mul_div, le_div_iff₀ hc]
  calc ‖toEuclideanLin C (Pr ξ)‖ ^ 2 * c ≤ (‖C‖ * ‖Pr ξ‖) ^ 2 * c := by
        gcongr
        exact norm_toEuclideanLin_apply_le C _
    _ = ‖C‖ ^ 2 * (c * ‖Pr ξ‖ ^ 2) := by ring
    _ ≤ ‖C‖ ^ 2 * re ⟪ξ, toEuclideanLin P ξ⟫_𝕜 := by
        gcongr
        exact hcV ξ

/-- Proposition 4.2.1 (a) from the certificate (pp. 43–44): if `‖D^K‖ < 1/r` and
`‖f(ξ) − Kξ‖ ≤ r‖ξ‖` for all `ξ`, then `(A, B, C, D, f)` is globally stable. -/
theorem proposition421a : Proposition421a 𝕜 := by
  intro m n p S K r f hr hcert hD hf
  obtain ⟨P, hP, hker, hV⟩ := hcert.exists_storage
  obtain ⟨M, hM0, hM⟩ := exists_norm_sq_le_of_ker_le hP S.C hker
  obtain ⟨c, hc, a, ha, hstate⟩ :=
    (S.loopShift K).norm_state_le_of_schurStable hcert.schurStable
  have hrD : r * ‖(S.loopShift K).D‖ < 1 := by
    rw [lt_div_iff₀ hr] at hD
    linarith
  -- `‖Cx(t)‖ ≤ c₃‖x(0)‖` and `‖y(t)‖ ≤ c₄‖x(0)‖`.
  obtain ⟨c₃, hc₃⟩ : ∃ c₃ : ℝ, c₃ = Real.sqrt (M * ‖P‖) := ⟨_, rfl⟩
  obtain ⟨c₄, hc₄⟩ : ∃ c₄ : ℝ,
      c₄ = ‖(1 - S.D * K)⁻¹‖ * c₃ / (1 - r * ‖(S.loopShift K).D‖) := ⟨_, rfl⟩
  have hc₃0 : 0 ≤ c₃ := hc₃ ▸ Real.sqrt_nonneg _
  have hc₄0 : 0 ≤ c₄ := by
    rw [hc₄]
    exact div_nonneg (by positivity) (by linarith)
  refine ⟨c * (1 + r * c₄) + c₄ + 1, by positivity, fun x y hxy ↦ ?_⟩
  have hbeh : (f ∘ y, x, y) ∈ S.behaviour := hxy
  have hbehK := (S.mem_behaviour_loopShift_iff hcert.admissible _ x y).1 hbeh
  -- `V(x(t))` does not increase, because `‖f(y) − Ky‖ ≤ r‖y‖`.
  have hVmono (t : ℕ) :
      re ⟪x t, toEuclideanLin P (x t)⟫_𝕜 ≤ re ⟪x 0, toEuclideanLin P (x 0)⟫_𝕜 := by
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
      have h1 := hV _ x y hbeh t
      have h2 : ‖f (y t) - toEuclideanLin K (y t)‖ ^ 2 ≤ r ^ 2 * ‖y t‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hf (y t)) 2
      simp only [Function.comp_apply] at h1
      linarith
  -- `‖Cx(t)‖² ≤ M V(x(t)) ≤ M V(x(0)) ≤ M‖P‖‖x(0)‖²`.
  have hCx (t : ℕ) : ‖toEuclideanLin S.C (x t)‖ ≤ c₃ * ‖x 0‖ := by
    have h := (hM (x t)).trans (mul_le_mul_of_nonneg_left
      ((hVmono t).trans (re_inner_le_norm_mul_sq P (x 0))) hM0)
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, hc₃, Real.sq_sqrt (by positivity)]
    linarith [show M * (‖P‖ * ‖x 0‖ ^ 2) = M * ‖P‖ * ‖x 0‖ ^ 2 by ring]
  -- `y(t) = C_K x(t) + D_K (f(y(t)) − Ky(t))`, with `‖D_K‖ < 1/r`.
  have hy (t : ℕ) : ‖y t‖ ≤ c₄ * ‖x 0‖ := by
    have hK := (LinearSystem.mem_behaviour.1 hbehK t).2
    simp only [LinearSystem.loopShift_C, Function.comp_apply, toLpLin_mul_same,
      LinearMap.comp_apply] at hK
    have h1 : ‖y t‖ ≤ ‖(1 - S.D * K)⁻¹‖ * ‖toEuclideanLin S.C (x t)‖ +
        ‖(S.loopShift K).D‖ * ‖f (y t) - toEuclideanLin K (y t)‖ :=
      calc ‖y t‖ = ‖toEuclideanLin (1 - S.D * K)⁻¹ (toEuclideanLin S.C (x t)) +
            toEuclideanLin (S.loopShift K).D (f (y t) - toEuclideanLin K (y t))‖ :=
            congrArg norm hK
        _ ≤ _ := norm_add_le _ _
        _ ≤ _ := add_le_add (norm_toEuclideanLin_apply_le _ _)
            (norm_toEuclideanLin_apply_le _ _)
    rw [hc₄, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left (hCx t) (norm_nonneg (1 - S.D * K)⁻¹),
      mul_le_mul_of_nonneg_left (hf (y t)) (norm_nonneg (S.loopShift K).D)]
  -- The state bound for `A_K`, with input `f ∘ y − Ky`.
  have hx (t : ℕ) : ‖x t‖ ≤ c * (1 + r * c₄) * ‖x 0‖ := by
    refine (hstate _ x y hbehK t).trans ?_
    calc _ ≤ c * 1 * ‖x 0‖ + c * (r * c₄ * ‖x 0‖) := by
          gcongr
          · exact pow_le_one₀ ha.1.le ha.2.le
          · refine Finset.sup'_le _ _ fun s _ ↦ ?_
            calc ‖f (y s) - toEuclideanLin K (y s)‖ ≤ r * ‖y s‖ := hf (y s)
              _ ≤ r * (c₄ * ‖x 0‖) := mul_le_mul_of_nonneg_left (hy s) hr.le
              _ = r * c₄ * ‖x 0‖ := by ring
      _ = c * (1 + r * c₄) * ‖x 0‖ := by ring
  have hc0 : 0 ≤ c * (1 + r * c₄) := by positivity
  exact fun t ↦ ⟨(hx t).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)),
    (hy t).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))⟩

end LureStability
