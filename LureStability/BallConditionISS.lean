module

public import LureStability.CircleCriterion
public import LureStability.ComparisonEstimates
public import LureStability.GrowthCondition
public import LureStability.OutputInjection
public import LureStability.QuadraticForm
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Theorem 5.3.1 from the certificate

The proof of Theorem 5.3.1 (pp. 70–73) in three steps.

* Step 1, the estimate (5.3.4) for `V(ξ) = ⟨Pξ, ξ⟩`:
  `LinearSystem.exists_storage_estimate`. It rests on the pointwise estimate
  `exists_norm_add_sq_le`: if `‖v‖ ≤ rs − α(s)`, then
  `‖v + μ‖² − r²s² ≤ −(r/2) s α(s) + γ(‖μ‖)`.
* Step 2, the function `W(ξ) := α₁(cU(ξ))`. `LinearSystem.exists_injection_estimate` gives
  `U` and the estimate (5.3.6) from Lemma 2.3.1. `IsClassKInfGC.exists_step` gives `c`, `η` and
  the estimate for `W`, with `α₁ ∈ K∞^GC` and numbers in place of `U(x(t))`, `U(x(t + 1))`,
  `‖x(t)‖²`, `‖y(t)‖²` and `‖d(t)‖²`.
* Step 3, `theorem531`: `V + W` is an ISS-Lyapunov function, with
  `α₁(s) := (r/2)√s α(√s)`, so the system is ISS by Proposition 5.2.4.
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


/-- A positive constant multiple of a `K∞^GC` function is in `K∞^GC`. -/
theorem IsClassKInfGC.const_mul {α : ℝ≥0 → ℝ≥0} (hα : IsClassKInfGC α) {c : ℝ≥0} (hc : 0 < c) :
    IsClassKInfGC fun s ↦ c * α s where
  toIsClassKInf := (isClassKInf_const_mul hc).comp hα.toIsClassKInf
  growth ε hε := by
    simpa only [← mul_tsub] using (hα.growth ε hε).const_mul_atTop hc

/-- A positive definite `Q` has `c‖ξ‖² ≤ ⟨Qξ, ξ⟩` for some `c > 0`. -/
theorem exists_mul_norm_sq_le_of_posDef {Q : Matrix (Fin n) (Fin n) 𝕜} (hQ : Q.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ ξ, c * ‖ξ‖ ^ 2 ≤ re ⟪ξ, toEuclideanLin Q ξ⟫_𝕜 := by
  obtain ⟨Pr, hidem, hker, c, hc, hcV⟩ := exists_projection_of_posSemidef hQ.posSemidef
  -- `ker Q = 0`, so the projection `Π` of Lemma 2.2.1 is the identity.
  have hQinj : LinearMap.ker (toEuclideanLin Q) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro ξ hξ
    by_contra hne
    have hpos := hQ.re_dotProduct_pos (x := WithLp.ofLp ξ) (by simpa using hne)
    have hinner : star (WithLp.ofLp ξ) ⬝ᵥ (Q *ᵥ WithLp.ofLp ξ) =
        ⟪WithLp.toLp 2 (WithLp.ofLp ξ),
          toEuclideanLin Q (WithLp.toLp 2 (WithLp.ofLp ξ))⟫_𝕜 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      simp [Matrix.toLpLin_apply]
    rw [hinner, WithLp.toLp_ofLp, hξ, inner_zero_right, map_zero] at hpos
    exact lt_irrefl _ hpos
  refine ⟨c, hc, fun ξ ↦ ?_⟩
  have hPr : Pr ξ = ξ := by
    have h : Pr ξ - ξ ∈ LinearMap.ker Pr := by
      rw [LinearMap.mem_ker, map_sub, ← mul_apply_eq_comp, hidem.eq, sub_self]
    rw [hker, hQinj, Submodule.mem_bot, sub_eq_zero] at h
    exact h
  simpa [hPr] using hcV ξ

/-- The estimate (5.3.6) (p. 71): for a detectable system with `‖f(ξ) − Kξ‖ ≤ r‖ξ‖`, some `U`
with `c₄‖ξ‖² ≤ U(ξ) ≤ c₂‖ξ‖²` and some `δ₁ ∈ (0, c₂]` satisfy
`U(x(t + 1)) − U(x(t)) ≤ −δ₁‖x(t)‖² + ‖y(t)‖² + ‖d(t)‖²` along every
`(d, x, y) ∈ 𝔅_d(A, B, C, D, f)`. As in the thesis, `U` is a multiple of the quadratic form of
Lemma 2.3.1. -/
theorem LinearSystem.exists_injection_estimate (S : LinearSystem 𝕜 m n p) (hS : S.Detectable)
    {K : Matrix (Fin m) (Fin p) 𝕜} {r : ℝ}
    {f : EuclideanSpace 𝕜 (Fin p) → EuclideanSpace 𝕜 (Fin m)}
    (hf : ∀ ξ, ‖f ξ - toEuclideanLin K ξ‖ ≤ r * ‖ξ‖) :
    ∃ U : EuclideanSpace 𝕜 (Fin n) → ℝ, ∃ δ₁ c₂ c₄ : ℝ, 0 < δ₁ ∧ δ₁ ≤ c₂ ∧ 0 < c₄ ∧
      (∀ ξ, c₄ * ‖ξ‖ ^ 2 ≤ U ξ ∧ U ξ ≤ c₂ * ‖ξ‖ ^ 2) ∧
      ∀ d x y, (d, x, y) ∈ S.disturbedBehaviour f → ∀ t,
        U (x (t + 1)) - U (x t) ≤ -δ₁ * ‖x t‖ ^ 2 + ‖y t‖ ^ 2 + ‖d t‖ ^ 2 := by
  obtain ⟨Q, hQ, δ, hδ, hU⟩ := S.exists_lyapunov_of_detectable hS
  obtain ⟨c₄, hc₄, hc₄le⟩ := exists_mul_norm_sq_le_of_posDef hQ
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = 3 + 2 * (‖K‖ + r) ^ 2 := ⟨_, rfl⟩
  have hc₁0 : 0 < c₁ := by
    rw [hc₁]
    positivity
  refine ⟨fun ξ ↦ re ⟪ξ, toEuclideanLin Q ξ⟫_𝕜 / c₁, δ / c₁, ‖Q‖ / c₁ + δ / c₁, c₄ / c₁,
    by positivity, le_add_of_nonneg_left (by positivity), by positivity, fun ξ ↦ ⟨?_, ?_⟩,
    fun d x y hxy t ↦ ?_⟩
  · rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hc₄le ξ) hc₁0.le
  · have := re_inner_le_norm_mul_sq Q ξ
    rw [div_le_iff₀ hc₁0]
    nlinarith [sq_nonneg ‖ξ‖, mul_nonneg hδ.le (sq_nonneg ‖ξ‖),
      show (‖Q‖ / c₁ + δ / c₁) * ‖ξ‖ ^ 2 * c₁ = ‖Q‖ * ‖ξ‖ ^ 2 + δ * ‖ξ‖ ^ 2 by
        field_simp]
  · have h1 := hU _ x y hxy t
    simp only [Pi.add_apply, Function.comp_apply] at h1
    -- `‖f(y) + d‖² ≤ 2(‖K‖ + r)²‖y‖² + 2‖d‖²`.
    have hfy : ‖f (y t)‖ ≤ (‖K‖ + r) * ‖y t‖ :=
      calc ‖f (y t)‖ = ‖(f (y t) - toEuclideanLin K (y t)) + toEuclideanLin K (y t)‖ := by
            rw [sub_add_cancel]
        _ ≤ ‖f (y t) - toEuclideanLin K (y t)‖ + ‖toEuclideanLin K (y t)‖ := norm_add_le _ _
        _ ≤ r * ‖y t‖ + ‖K‖ * ‖y t‖ := add_le_add (hf (y t)) (norm_toEuclideanLin_apply_le K _)
        _ = (‖K‖ + r) * ‖y t‖ := by ring
    have hfd : ‖f (y t) + d t‖ ^ 2 ≤ 2 * ((‖K‖ + r) * ‖y t‖) ^ 2 + 2 * ‖d t‖ ^ 2 := by
      have h2 := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le (f (y t)) (d t)).trans
        (add_le_add hfy le_rfl)) 2
      nlinarith [sq_nonneg ((‖K‖ + r) * ‖y t‖ - ‖d t‖)]
    rw [div_sub_div_same, div_le_iff₀ hc₁0]
    have hY : (1 + 2 * (‖K‖ + r) ^ 2) * ‖y t‖ ^ 2 ≤ c₁ * ‖y t‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by rw [hc₁]; linarith) (sq_nonneg _)
    have hD : 2 * ‖d t‖ ^ 2 ≤ c₁ * ‖d t‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by rw [hc₁]; nlinarith [sq_nonneg (‖K‖ + r)]) (sq_nonneg _)
    have hX : (-(δ / c₁) * ‖x t‖ ^ 2 + ‖y t‖ ^ 2 + ‖d t‖ ^ 2) * c₁ =
        -δ * ‖x t‖ ^ 2 + c₁ * ‖y t‖ ^ 2 + c₁ * ‖d t‖ ^ 2 := by
      field_simp
    rw [hX]
    nlinarith [hfd, hY, hD]

/-- Step 2 of the proof of Theorem 5.3.1 (pp. 71–72), for numbers. Let `α₁ ∈ K∞^GC` and
`0 < δ₁ ≤ c₂`. Then some `c > 0` and `η ∈ K∞` give
`α₁(cu₁) + η(cδ₁X/2) ≤ α₁(cu₀) + α₁(Y) + α₁(D)` whenever `u₀ ≤ c₂X` and
`u₁ ≤ u₀ − δ₁X + Y + D`. With `u₀ = U(x(t))`, `u₁ = U(x(t + 1))`, `X = ‖x(t)‖²`, `Y = ‖y(t)‖²`
and `D = ‖d(t)‖²`, this is the thesis's estimate for `W(ξ) := α₁(cU(ξ))`. As in the thesis it
uses Lemma 5.1.11 (through Lemma 5.1.12) with `b := 1 + θ/2`, where `θ := δ₁/(2c₂)`, and
Lemma 5.1.8 with `a := 1/(1 + θ/4)` and `k := 1 + 4/θ`, and `c := 1/(2bk)`. -/
theorem IsClassKInfGC.exists_step {α₁ : ℝ≥0 → ℝ≥0} (hα₁ : IsClassKInfGC α₁) {δ₁ c₂ : ℝ≥0}
    (hδ₁ : 0 < δ₁) (hδc : δ₁ ≤ c₂) :
    ∃ c : ℝ≥0, 0 < c ∧ ∃ η : ℝ≥0 → ℝ≥0, IsClassKInf η ∧ ∀ u₀ u₁ X Y D : ℝ≥0, u₀ ≤ c₂ * X →
      (u₁ : ℝ) ≤ u₀ - δ₁ * X + Y + D →
      α₁ (c * u₁) + η (c * δ₁ * X / 2) ≤ α₁ (c * u₀) + α₁ Y + α₁ D := by
  have hc₂ : 0 < c₂ := hδ₁.trans_le hδc
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ≥0, θ = δ₁ / (2 * c₂) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by
    rw [hθ]
    positivity
  have hθc : (θ : ℝ) * (2 * c₂) = δ₁ := by
    rw [hθ]
    push_cast
    field_simp
  obtain ⟨η, hη, hηle⟩ := hα₁.exists_add_le (ε := θ / 2) (by positivity)
  obtain ⟨b, hb⟩ : ∃ b : ℝ≥0, b = 1 + θ / 2 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, a = (1 + θ / 4)⁻¹ := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ≥0, k = 1 + (θ / 4)⁻¹ := ⟨_, rfl⟩
  have hb0 : 0 < b := by
    rw [hb]
    positivity
  have hk0 : 0 < k := by
    rw [hk]
    positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, c = (2 * b * k)⁻¹ := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    positivity
  refine ⟨c, hc0, η, hη, fun u₀ u₁ X Y D hu₀ hu₁ ↦ ?_⟩
  -- `b(cu₁ + cδ₁X/2) ≤ a(cu₀) + bc(Y + D)`, since `b(u₀ − δ₁X/2) ≤ au₀`.
  have hmain : (1 + θ / 2) * (c * u₁ + c * δ₁ * X / 2) ≤ a * (c * u₀) + b * c * (Y + D) := by
    rw [← NNReal.coe_le_coe]
    have ha' : (a : ℝ) * (1 + θ / 4) = 1 := by
      rw [ha]
      push_cast
      field_simp
    have hθu : (θ : ℝ) * u₀ ≤ δ₁ * X / 2 := by
      have : (u₀ : ℝ) ≤ c₂ * X := by exact_mod_cast hu₀
      nlinarith [θ.coe_nonneg, X.coe_nonneg]
    have hab : (1 + (θ : ℝ) / 2) * (1 - θ) ≤ a := by
      have h1 : (1 + (θ : ℝ) / 2) * (1 - θ) * (1 + θ / 4) ≤ 1 := by
        nlinarith [θ.coe_nonneg, sq_nonneg (θ : ℝ), mul_nonneg (sq_nonneg (θ : ℝ)) θ.coe_nonneg]
      nlinarith [a.coe_nonneg, θ.coe_nonneg]
    have hu : (u₁ : ℝ) + δ₁ * X / 2 ≤ u₀ - δ₁ * X / 2 + Y + D := by linarith
    rw [hb] at *
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ (1 + θ / 2) * c),
      mul_le_mul_of_nonneg_right hab (by positivity : (0 : ℝ) ≤ c * u₀),
      mul_le_mul_of_nonneg_left hθu (by positivity : (0 : ℝ) ≤ (1 + θ / 2) * c),
      c.coe_nonneg, u₀.coe_nonneg]
  have hmono := hα₁.strictMono.monotone
  calc α₁ (c * u₁) + η (c * δ₁ * X / 2)
      ≤ α₁ ((1 + θ / 2) * (c * u₁ + c * δ₁ * X / 2)) := by
        have := hηle (c * u₁ + c * δ₁ * X / 2) (c * δ₁ * X / 2) le_add_self
        rwa [add_tsub_cancel_right] at this
    _ ≤ α₁ (a * (c * u₀) + b * c * (Y + D)) := hmono hmain
    _ ≤ α₁ ((1 + θ / 4) * (a * (c * u₀))) + α₁ ((1 + (θ / 4)⁻¹) * (b * c * (Y + D))) :=
        hα₁.toIsClassKInf.map_add_le (by positivity) _ _
    _ = α₁ (c * u₀) + α₁ ((Y + D) / 2) := by
        congr 2
        · rw [← mul_assoc, ha, mul_inv_cancel₀ (by positivity), one_mul]
        · rw [← hk, hc]
          field_simp
    _ ≤ α₁ (c * u₀) + (α₁ Y + α₁ D) := by
        refine add_le_add le_rfl ?_
        calc α₁ ((Y + D) / 2) ≤ α₁ (max Y D) := hmono (by
              rw [div_le_iff₀ two_pos]
              calc Y + D ≤ max Y D + max Y D := add_le_add (le_max_left _ _) (le_max_right _ _)
                _ = max Y D * 2 := by ring)
          _ = max (α₁ Y) (α₁ D) := hα₁.toIsClassK.map_max _ _
          _ ≤ α₁ Y + α₁ D := max_le le_self_add le_add_self
    _ = α₁ (c * u₀) + α₁ Y + α₁ D := (add_assoc _ _ _).symm


/-- Theorem 5.3.1 from the certificate (pp. 70–73): for a detectable system, if some `α ∈ K∞`
gives `‖f(ξ) − Kξ‖ ≤ r‖ξ‖ − α(‖ξ‖)` for all `ξ`, then `(A, B, C, D, f)` is ISS. -/
theorem theorem531 : Theorem531 𝕜 := by
  intro m n p S K r f hr hdet hcert ⟨α, hα, hf⟩
  obtain ⟨P, hP, -, hV⟩ := hcert.exists_storage
  -- Step 1: (5.3.4).
  obtain ⟨γ, hγ, hVest⟩ := S.exists_storage_estimate hr hα hf hV
  -- Step 2: `U` with (5.3.6), and `W := α₁ ∘ cU`.
  have hf' (ξ : EuclideanSpace 𝕜 (Fin p)) : ‖f ξ - toEuclideanLin K ξ‖ ≤ r * ‖ξ‖ :=
    (hf ξ).trans (by linarith [(α ‖ξ‖₊).coe_nonneg])
  obtain ⟨U, δ₁, c₂, c₄, hδ₁, hδc, hc₄, hUb, hUest⟩ := S.exists_injection_estimate hdet hf'
  obtain ⟨rn, hrn⟩ : ∃ rn : ℝ≥0, (rn : ℝ) = r := ⟨⟨r, hr.le⟩, rfl⟩
  have hrn0 : 0 < rn := by
    rw [← NNReal.coe_pos, hrn]
    exact hr
  obtain ⟨α₁, hα₁def⟩ : ∃ α₁ : ℝ≥0 → ℝ≥0,
      α₁ = fun s ↦ rn / 2 * (NNReal.sqrt s * α (NNReal.sqrt s)) := ⟨_, rfl⟩
  have hα₁ : IsClassKInfGC α₁ := hα₁def ▸ hα.isClassKInfGC_sqrt_mul.const_mul (half_pos hrn0)
  have hα₁sq (s : ℝ≥0) : (α₁ (s * s) : ℝ) = r / 2 * s * α s := by
    simp only [hα₁def, NNReal.sqrt_mul_self]
    push_cast
    rw [hrn]
    ring
  obtain ⟨δn, hδn⟩ : ∃ δn : ℝ≥0, (δn : ℝ) = δ₁ := ⟨⟨δ₁, hδ₁.le⟩, rfl⟩
  obtain ⟨c₂n, hc₂n⟩ : ∃ c₂n : ℝ≥0, (c₂n : ℝ) = c₂ := ⟨⟨c₂, hδ₁.le.trans hδc⟩, rfl⟩
  obtain ⟨c₄n, hc₄n⟩ : ∃ c₄n : ℝ≥0, (c₄n : ℝ) = c₄ := ⟨⟨c₄, hc₄.le⟩, rfl⟩
  have hδn0 : 0 < δn := by
    rw [← NNReal.coe_pos, hδn]
    exact hδ₁
  have hc₄n0 : 0 < c₄n := by
    rw [← NNReal.coe_pos, hc₄n]
    exact hc₄
  have hc₂n0 : 0 < c₂n := by
    rw [← NNReal.coe_pos, hc₂n]
    exact hδ₁.trans_le hδc
  obtain ⟨c, hc0, η, hη, hstep⟩ :=
    hα₁.exists_step (δ₁ := δn) (c₂ := c₂n) hδn0 (by rw [← NNReal.coe_le_coe, hδn, hc₂n]; exact hδc)
  have hU0 (ξ : EuclideanSpace 𝕜 (Fin n)) : 0 ≤ U ξ := by nlinarith [hUb ξ, sq_nonneg ‖ξ‖]
  obtain ⟨Un, hUn⟩ : ∃ Un : EuclideanSpace 𝕜 (Fin n) → ℝ≥0, ∀ ξ, (Un ξ : ℝ) = U ξ :=
    ⟨fun ξ ↦ ⟨U ξ, hU0 ξ⟩, fun _ ↦ rfl⟩
  obtain ⟨Vn, hVn⟩ : ∃ Vn : EuclideanSpace 𝕜 (Fin n) → ℝ≥0,
      ∀ ξ, (Vn ξ : ℝ) = re ⟪ξ, toEuclideanLin P ξ⟫_𝕜 :=
    ⟨fun ξ ↦ ⟨_, (isPositive_toEuclideanLin_iff.mpr hP).re_inner_nonneg_right ξ⟩, fun _ ↦ rfl⟩
  have hsq := isClassKInf_id.mul isClassKInf_id
  -- Step 3: `V + W` is an ISS-Lyapunov function (Proposition 5.2.4).
  refine LinearSystem.IsISSLyapunov.isISS (V := fun ξ ↦ Vn ξ + α₁ (c * Un ξ)) ⟨?_, ?_⟩
  · -- `α₁(cc₄‖ξ‖²) ≤ V(ξ) + W(ξ) ≤ (‖P‖ + 1)‖ξ‖² + α₁(cc₂‖ξ‖²)`.
    refine ⟨fun s ↦ α₁ (c * c₄n * (s * s)),
      fun s ↦ (‖P‖₊ + 1) * (s * s) + α₁ (c * c₂n * (s * s)),
      hα₁.toIsClassKInf.comp ((isClassKInf_const_mul (mul_pos hc0 hc₄n0)).comp hsq),
      ((isClassKInf_const_mul (by positivity)).comp hsq).add
        (hα₁.toIsClassKInf.comp ((isClassKInf_const_mul (mul_pos hc0 hc₂n0)).comp hsq)),
      fun ξ ↦ ⟨?_, ?_⟩⟩
    · refine (hα₁.strictMono.monotone ?_).trans le_add_self
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      rw [← NNReal.coe_le_coe]
      push_cast
      rw [hc₄n, hUn]
      nlinarith [(hUb ξ).1]
    · refine add_le_add ?_ (hα₁.strictMono.monotone ?_)
      · rw [← NNReal.coe_le_coe]
        push_cast
        rw [hVn]
        nlinarith [re_inner_le_norm_mul_sq P ξ, sq_nonneg ‖ξ‖]
      · rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        rw [← NNReal.coe_le_coe]
        push_cast
        rw [hc₂n, hUn]
        nlinarith [(hUb ξ).2]
  · refine ⟨fun s ↦ η (c * δn * (s * s) / 2), fun s ↦ γ s + α₁ (s * s),
      hη.comp (isClassKInf_div_two.comp ((isClassKInf_const_mul (mul_pos hc0 hδn0)).comp hsq)),
      hγ.add (hα₁.toIsClassKInf.comp hsq), fun d x y hxy t ↦ ?_⟩
    have hu₀ : Un (x t) ≤ c₂n * (‖x t‖₊ * ‖x t‖₊) := by
      rw [← NNReal.coe_le_coe]
      push_cast
      rw [hc₂n, hUn]
      nlinarith [(hUb (x t)).2]
    have hu₁ : (Un (x (t + 1)) : ℝ) ≤ Un (x t) - δn * (‖x t‖₊ * ‖x t‖₊ : ℝ≥0) +
        (‖y t‖₊ * ‖y t‖₊ : ℝ≥0) + (‖d t‖₊ * ‖d t‖₊ : ℝ≥0) := by
      push_cast
      rw [hδn, hUn, hUn]
      nlinarith [hUest d x y hxy t]
    have h1 : (α₁ (c * Un (x (t + 1))) : ℝ) + η (c * δn * (‖x t‖₊ * ‖x t‖₊) / 2) ≤
        α₁ (c * Un (x t)) + α₁ (‖y t‖₊ * ‖y t‖₊) + α₁ (‖d t‖₊ * ‖d t‖₊) := by
      exact_mod_cast hstep _ _ _ _ _ hu₀ hu₁
    have h2 := hVest d x y hxy t
    rw [hα₁sq] at h1
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [hVn, hVn]
    simp only [coe_nnNorm] at h1
    linarith

end LureStability
