module

public import LureStability.Certificate
public import LureStability.ComparisonEstimates

/-!
# Theorem 5.3.1 from the certificate

The proof of Theorem 5.3.1 (pp. 70–73) in three steps.

* Step 1, the estimate (5.3.4) for `V(ξ) = ⟨Pξ, ξ⟩`:
  `LinearSystem.exists_storage_estimate`. It rests on the pointwise estimate
  `exists_norm_add_sq_le`: if `‖v‖ ≤ rs − α(s)`, then
  `‖v + μ‖² − r²s² ≤ −(r/2) s α(s) + γ(‖μ‖)`.
-/

@[expose] public section

open Filter Matrix RCLike Topology
open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator NNReal

namespace LureStability

variable {𝕜 : Type*} [RCLike 𝕜] {m n p : ℕ}

/-- The pointwise estimate behind (5.3.4) (p. 71): for `α ∈ K∞` and `r > 0` there is `γ ∈ K∞`
such that `‖v‖ ≤ rs − α(s)` implies `‖v + μ‖² − r²s² ≤ −(r/2) s α(s) + γ(‖μ‖)`. As in the thesis,
`γ(s) := 2rγ̃(s) + s²` with `γ̃` from Lemma 5.1.9 for `α/4`. -/
theorem exists_norm_add_sq_le {E : Type*} [SeminormedAddCommGroup E] {α : ℝ≥0 → ℝ≥0}
    (hα : IsClassKInf α) {r : ℝ≥0} (hr : 0 < r) :
    ∃ γ : ℝ≥0 → ℝ≥0, IsClassKInf γ ∧ ∀ (v μ : E) (s : ℝ≥0), ‖v‖ ≤ r * s - α s →
      ‖v + μ‖ ^ 2 - r ^ 2 * s ^ 2 ≤ -(r / 2 * s * α s) + γ ‖μ‖₊ := by
  obtain ⟨γ₁, hγ₁, hγ₁le⟩ :=
    (isClassKInf_div_two.comp (isClassKInf_div_two.comp hα)).exists_mul_le
  refine ⟨fun s ↦ 2 * r * γ₁ s + s * s,
    ((isClassKInf_const_mul (by positivity)).comp hγ₁).add (isClassKInf_id.mul isClassKInf_id),
    fun v μ s hv ↦ ?_⟩
  have hA0 : (0 : ℝ) ≤ α s := (α s).coe_nonneg
  have hAs : (α s : ℝ) ≤ r * s := by linarith [norm_nonneg v]
  have h59 : (s : ℝ) * ‖μ‖ ≤ s * (α s / 2 / 2) + γ₁ ‖μ‖₊ := by
    exact_mod_cast hγ₁le s ‖μ‖₊
  have hsq : ‖v + μ‖ ^ 2 ≤ (‖v‖ + ‖μ‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le v μ) 2
  have h1 : ‖v‖ ^ 2 ≤ (r * s - α s) ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hv 2
  have h2 : ‖v‖ * ‖μ‖ ≤ r * s * ‖μ‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg μ)
  have h3 : (α s : ℝ) * α s ≤ r * s * α s := mul_le_mul_of_nonneg_right hAs hA0
  have h4 : (r : ℝ) * (s * ‖μ‖) ≤ r * (s * (α s / 2 / 2) + γ₁ ‖μ‖₊) :=
    mul_le_mul_of_nonneg_left h59 r.coe_nonneg
  push_cast
  nlinarith [hsq, h1, h2, h3, h4]

/-- Step 1 of the proof of Theorem 5.3.1, the estimate (5.3.4) (pp. 70–71): if `V(ξ) = ⟨Pξ, ξ⟩`
satisfies the certificate's inequality and `‖f(ξ) − Kξ‖ ≤ r‖ξ‖ − α(‖ξ‖)` for all `ξ`, then some
`γ ∈ K∞` has `V(x(t + 1)) − V(x(t)) ≤ −(r/2)‖y(t)‖ α(‖y(t)‖) + γ(‖d(t)‖)` along every
`(d, x, y) ∈ 𝔅_d(A, B, C, D, f)`. -/
theorem LinearSystem.exists_storage_estimate (S : LinearSystem 𝕜 m n p)
    {K : Matrix (Fin m) (Fin p) 𝕜} {r : ℝ} (hr : 0 < r)
    {f : EuclideanSpace 𝕜 (Fin p) → EuclideanSpace 𝕜 (Fin m)} {α : ℝ≥0 → ℝ≥0}
    (hα : IsClassKInf α) (hf : ∀ ξ, ‖f ξ - toEuclideanLin K ξ‖ ≤ r * ‖ξ‖ - α ‖ξ‖₊)
    {P : Matrix (Fin n) (Fin n) 𝕜}
    (hV : ∀ u x y, (u, x, y) ∈ S.behaviour → ∀ t,
      re ⟪x (t + 1), toEuclideanLin P (x (t + 1))⟫_𝕜 - re ⟪x t, toEuclideanLin P (x t)⟫_𝕜 ≤
        ‖u t - toEuclideanLin K (y t)‖ ^ 2 - r ^ 2 * ‖y t‖ ^ 2) :
    ∃ γ : ℝ≥0 → ℝ≥0, IsClassKInf γ ∧ ∀ d x y, (d, x, y) ∈ S.disturbedBehaviour f → ∀ t,
      re ⟪x (t + 1), toEuclideanLin P (x (t + 1))⟫_𝕜 - re ⟪x t, toEuclideanLin P (x t)⟫_𝕜 ≤
        -(r / 2 * ‖y t‖ * α ‖y t‖₊) + γ ‖d t‖₊ := by
  obtain ⟨rn, hrn⟩ : ∃ rn : ℝ≥0, (rn : ℝ) = r := ⟨⟨r, hr.le⟩, rfl⟩
  have hrn0 : 0 < rn := by
    rw [← NNReal.coe_pos, hrn]
    exact hr
  obtain ⟨γ, hγ, hle⟩ := exists_norm_add_sq_le (E := EuclideanSpace 𝕜 (Fin m)) hα hrn0
  refine ⟨γ, hγ, fun d x y hxy t ↦ ?_⟩
  have h1 := hV _ x y hxy t
  have h2 := hle (f (y t) - toEuclideanLin K (y t)) (d t) ‖y t‖₊ (by
    rw [hrn]
    simpa using hf (y t))
  simp only [Pi.add_apply, Function.comp_apply] at h1
  rw [show f (y t) + d t - toEuclideanLin K (y t) =
    f (y t) - toEuclideanLin K (y t) + d t by abel] at h1
  simp only [coe_nnNorm, hrn] at h2
  linarith

end LureStability
