module

public import LureStability.BoundedRealQuadraticForm
public import LureStability.BallCondition

/-!
# Exponential ISS: Definition 5.5.1 and Lemma 5.5.2

* Definition 5.5.1 (p. 79), `LinearSystem.IsExpISS`: the Lur'e system `(A, B, C, D, f)` is
  exponentially ISS if `‖x(t)‖ ≤ c₁ aᵗ ‖x(0)‖ + c₂ ‖d‖∞` for some `c₁, c₂ > 0` and `a ∈ (0, 1)`.
* `truncNorm u t := (Σ_{j ≤ t} ‖u(j)‖²)^{1/2}`, the `ℓ²` norm `‖π_t u‖₂` of the truncation of `u`
  at `t` (p. 79), with its triangle inequality (`truncNorm_add_le`).
* Lemma 5.5.2 (p. 79), `BoundedRealLemma.exists_truncNorm_le`: for a stabilizable and detectable
  system with `‖G‖_H∞ < ∞` there is `c > 0` with `‖π_t y‖₂ ≤ c‖x(0)‖ + ‖G‖_H∞ ‖π_t u‖₂` along
  every trajectory.

The thesis proves Lemma 5.5.2 from "`ℓ²` gain `= ‖G‖_H∞`", citing Hinrichsen and Pritchard
[25, Theorem 2.3.28], and from `σ(A) ⊆ 𝔻` (Lemma 3.2.2). Here it comes from Lemma 2.2.3 instead,
and needs neither. For every `γ > ‖G‖_H∞`, Lemma 2.2.5 in its general form gives `P ≥ 0` with
`V(Aξ + Bu) − V(ξ) ≤ ‖u‖² − γ⁻²‖Cξ + Du‖²`. Its hypothesis `‖G(z₀)‖ < γ` holds at `z₀ = 1`, as a
bound on `|z| > 1` extends to the unit circle. Summing the inequality along a trajectory gives
`‖π_t y‖₂² ≤ γ²(‖π_t u‖₂² + V(x(0)))` (`LinearSystem.sum_norm_sq_le_of_storage`). Split the
trajectory into the free response `w(t) := CAᵗx(0)` and the response from `x(0) = 0`. For `w`,
`γ := ‖G‖_H∞ + 1` gives `‖π_t w‖₂ ≤ c‖x(0)‖`. The response from `0` has
`‖π_t ỹ‖₂ ≤ γ‖π_t u‖₂` for every `γ > ‖G‖_H∞`, hence also for `γ = ‖G‖_H∞`.
-/

@[expose] public section

open Filter Matrix RCLike Topology
open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator ENNReal

namespace LureStability

variable {𝕜 : Type*} [RCLike 𝕜] {m n p : ℕ}

namespace LinearSystem

/-- Definition 5.5.1: the Lur'e system `(A, B, C, D, f)` is (globally) exponentially
input-to-state stable if there are `c₁, c₂ > 0` and `a ∈ (0, 1)` with
`‖x(t)‖ ≤ c₁ aᵗ ‖x(0)‖ + c₂ ‖d‖∞` for all `t` and all `(d, x, y) ∈ 𝔅_d(A, B, C, D, f)` with
`d ∈ ℓ∞`. -/
def IsExpISS (S : LinearSystem 𝕜 m n p)
    (f : EuclideanSpace 𝕜 (Fin p) → EuclideanSpace 𝕜 (Fin m)) : Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ a ∈ Set.Ioo (0 : ℝ) 1, ∀ d x y,
    (d, x, y) ∈ S.disturbedBehaviour f → BddAbove (Set.range fun t ↦ ‖d t‖) →
      ∀ t, ‖x t‖ ≤ c₁ * a ^ t * ‖x 0‖ + c₂ * ⨆ t, ‖d t‖

end LinearSystem

/-- `‖π_t u‖₂ = (Σ_{j ≤ t} ‖u(j)‖²)^{1/2}`: the `ℓ²` norm of the truncation `π_t u` of `u` at `t`
(p. 79). -/
noncomputable def truncNorm {E : Type*} [Norm E] (u : ℕ → E) (t : ℕ) : ℝ :=
  √(∑ j ∈ Finset.range (t + 1), ‖u j‖ ^ 2)

theorem truncNorm_nonneg {E : Type*} [Norm E] (u : ℕ → E) (t : ℕ) : 0 ≤ truncNorm u t :=
  Real.sqrt_nonneg _

/-- The triangle inequality for `‖π_t ·‖₂`, from the Cauchy–Schwarz inequality. -/
theorem truncNorm_add_le {E : Type*} [SeminormedAddCommGroup E] (u v : ℕ → E) (t : ℕ) :
    truncNorm (u + v) t ≤ truncNorm u t + truncNorm v t := by
  have ha : 0 ≤ ∑ j ∈ Finset.range (t + 1), ‖u j‖ ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hb : 0 ≤ ∑ j ∈ Finset.range (t + 1), ‖v j‖ ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range (t + 1)) (fun j ↦ ‖u j‖)
    (fun j ↦ ‖v j‖)
  have hle : ∑ j ∈ Finset.range (t + 1), ‖(u + v) j‖ ^ 2 ≤
      (truncNorm u t + truncNorm v t) ^ 2 := by
    calc ∑ j ∈ Finset.range (t + 1), ‖(u + v) j‖ ^ 2
        ≤ ∑ j ∈ Finset.range (t + 1), (‖u j‖ ^ 2 + 2 * (‖u j‖ * ‖v j‖) + ‖v j‖ ^ 2) :=
          Finset.sum_le_sum fun j _ ↦
            (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (u j) (v j)) 2).trans_eq (by ring)
      _ = ∑ j ∈ Finset.range (t + 1), ‖u j‖ ^ 2 +
            2 * ∑ j ∈ Finset.range (t + 1), ‖u j‖ * ‖v j‖ +
            ∑ j ∈ Finset.range (t + 1), ‖v j‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ (truncNorm u t + truncNorm v t) ^ 2 := by
          rw [truncNorm, truncNorm, add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
          linarith [hcs]
  calc truncNorm (u + v) t ≤ √((truncNorm u t + truncNorm v t) ^ 2) := Real.sqrt_le_sqrt hle
    _ = truncNorm u t + truncNorm v t :=
        Real.sqrt_sq (add_nonneg (truncNorm_nonneg u t) (truncNorm_nonneg v t))

/-- Summing `V(t + 1) − V(t) ≤ a(t) − b(t)`: `Σ_{j < t} b(j) + V(t) ≤ Σ_{j < t} a(j) + V(0)`. -/
theorem sum_add_le_of_step {V a b : ℕ → ℝ} (h : ∀ t, V (t + 1) - V t ≤ a t - b t) (t : ℕ) :
    ∑ j ∈ Finset.range t, b j + V t ≤ ∑ j ∈ Finset.range t, a j + V 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith [h t]

/-- Summing a dissipation inequality. If `P ≥ 0` and `γ > 0` satisfy
`V(Aξ + Bu) − V(ξ) ≤ ‖u‖² − γ⁻²‖Cξ + Du‖²` for all `ξ` and `u`, then
`‖π_t y‖₂² ≤ γ²(‖π_t u‖₂² + V(x(0)))` along every trajectory `(u, x, y)`. -/
theorem LinearSystem.sum_norm_sq_le_of_storage {S : LinearSystem 𝕜 m n p}
    {P : Matrix (Fin n) (Fin n) 𝕜} (hP : P.PosSemidef) {γ : ℝ} (hγ : 0 < γ)
    (hdiss : ∀ ξ u, re ⟪toEuclideanLin S.A ξ + toEuclideanLin S.B u,
        toEuclideanLin P (toEuclideanLin S.A ξ + toEuclideanLin S.B u)⟫_𝕜 -
      re ⟪ξ, toEuclideanLin P ξ⟫_𝕜 ≤
        ‖u‖ ^ 2 - γ⁻¹ ^ 2 * ‖toEuclideanLin S.C ξ + toEuclideanLin S.D u‖ ^ 2)
    {u : ℕ → EuclideanSpace 𝕜 (Fin m)} {x : ℕ → EuclideanSpace 𝕜 (Fin n)}
    {y : ℕ → EuclideanSpace 𝕜 (Fin p)} (h : (u, x, y) ∈ S.behaviour) (t : ℕ) :
    ∑ j ∈ Finset.range (t + 1), ‖y j‖ ^ 2 ≤
      γ ^ 2 * (∑ j ∈ Finset.range (t + 1), ‖u j‖ ^ 2 + re ⟪x 0, toEuclideanLin P (x 0)⟫_𝕜) := by
  have hstep : ∀ j, re ⟪x (j + 1), toEuclideanLin P (x (j + 1))⟫_𝕜 -
      re ⟪x j, toEuclideanLin P (x j)⟫_𝕜 ≤ ‖u j‖ ^ 2 - γ⁻¹ ^ 2 * ‖y j‖ ^ 2 := fun j ↦ by
    obtain ⟨hx, hy⟩ := mem_behaviour.mp h j
    rw [hx, hy]
    exact hdiss (x j) (u j)
  have hsum : ∑ j ∈ Finset.range (t + 1), γ⁻¹ ^ 2 * ‖y j‖ ^ 2 +
      re ⟪x (t + 1), toEuclideanLin P (x (t + 1))⟫_𝕜 ≤
        ∑ j ∈ Finset.range (t + 1), ‖u j‖ ^ 2 + re ⟪x 0, toEuclideanLin P (x 0)⟫_𝕜 :=
    sum_add_le_of_step (V := fun j ↦ re ⟪x j, toEuclideanLin P (x j)⟫_𝕜)
      (a := fun j ↦ ‖u j‖ ^ 2) (b := fun j ↦ γ⁻¹ ^ 2 * ‖y j‖ ^ 2) hstep (t + 1)
  have hV := (isPositive_toEuclideanLin_iff.mpr hP).re_inner_nonneg_right (x (t + 1))
  rw [← Finset.mul_sum] at hsum
  have h1 : γ⁻¹ ^ 2 * ∑ j ∈ Finset.range (t + 1), ‖y j‖ ^ 2 ≤
      ∑ j ∈ Finset.range (t + 1), ‖u j‖ ^ 2 + re ⟪x 0, toEuclideanLin P (x 0)⟫_𝕜 := by
    linarith
  have hγ2 : γ ^ 2 * γ⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hγ.ne', one_pow]
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg γ)
  rw [← mul_assoc, hγ2, one_mul] at h2
  exact h2

/-- Lemma 5.5.2: for a stabilizable and detectable system with `‖G‖_H∞ < ∞` there is `c > 0`
with `‖π_t y‖₂ ≤ c‖x(0)‖ + ‖G‖_H∞ ‖π_t u‖₂` for all `t` and all `(u, x, y) ∈ 𝔅(A, B, C, D)`. -/
theorem BoundedRealLemma.exists_truncNorm_le (hBRL : BoundedRealLemma)
    (S : LinearSystem 𝕜 m n p) (hS : S.Stabilizable) (hD : S.Detectable)
    (hG : hInfNorm S.complexify.transferFunction ≠ ⊤) :
    ∃ c > 0, ∀ u x y, (u, x, y) ∈ S.behaviour → ∀ t,
      truncNorm y t ≤
        c * ‖x 0‖ + (hInfNorm S.complexify.transferFunction).toReal * truncNorm u t := by
  have hγ₀ : 0 ≤ (hInfNorm S.complexify.transferFunction).toReal := ENNReal.toReal_nonneg
  have hle := (hInfNorm_le_ofReal_iff hγ₀).mp (ENNReal.ofReal_toReal hG).ge
  -- For every `γ > ‖G‖_H∞`, Lemma 2.2.5 in its general form gives a storage function.
  have hstor : ∀ γ, (hInfNorm S.complexify.transferFunction).toReal < γ →
      ∃ P : Matrix (Fin n) (Fin n) 𝕜, P.PosSemidef ∧ ∀ ξ u,
        re ⟪toEuclideanLin S.A ξ + toEuclideanLin S.B u,
            toEuclideanLin P (toEuclideanLin S.A ξ + toEuclideanLin S.B u)⟫_𝕜 -
          re ⟪ξ, toEuclideanLin P ξ⟫_𝕜 ≤
            ‖u‖ ^ 2 - γ⁻¹ ^ 2 * ‖toEuclideanLin S.C ξ + toEuclideanLin S.D u‖ ^ 2 := by
    intro γ hγ
    have hγ0 : 0 < γ := hγ₀.trans_lt hγ
    obtain ⟨P, hP, -, hdiss⟩ := hBRL.exists_storage_of_le S hS hD (inv_pos.mpr hγ0)
      (by
        rw [one_div, inv_inv, ← ENNReal.ofReal_toReal hG]
        exact ENNReal.ofReal_le_ofReal hγ.le)
      ⟨1, norm_one, by
        rw [one_div, inv_inv]
        exact (S.complexify.norm_transferFunction_le_of_one_le hle norm_one.ge).trans_lt hγ⟩
    exact ⟨P, hP, hdiss⟩
  have hγ₁ : 0 < (hInfNorm S.complexify.transferFunction).toReal + 1 := by linarith
  obtain ⟨P₁, hP₁, hdiss₁⟩ := hstor _ (lt_add_one _)
  refine ⟨((hInfNorm S.complexify.transferFunction).toReal + 1) * √‖P₁‖ + 1,
    add_pos_of_nonneg_of_pos (mul_nonneg hγ₁.le (Real.sqrt_nonneg _)) one_pos,
    fun u x y h t ↦ ?_⟩
  have hpow : ∀ j, toEuclideanLin (S.A ^ (j + 1)) (x 0) =
      toEuclideanLin S.A (toEuclideanLin (S.A ^ j) (x 0)) := fun j ↦ by
    rw [pow_succ', toLpLin_mul_same, LinearMap.comp_apply]
  -- The free response `w(t) := CAᵗx(0)` and the response `y − w` from `x(0) = 0`.
  have hfree : ((fun _ ↦ (0 : EuclideanSpace 𝕜 (Fin m))),
      (fun j ↦ toEuclideanLin (S.A ^ j) (x 0)),
      (fun j ↦ toEuclideanLin S.C (toEuclideanLin (S.A ^ j) (x 0)))) ∈ S.behaviour := by
    refine LinearSystem.mem_behaviour.mpr fun j ↦ ⟨?_, ?_⟩
    · simp only [hpow, map_zero, add_zero]
    · simp only [map_zero, add_zero]
  have hforced : (u, (fun j ↦ x j - toEuclideanLin (S.A ^ j) (x 0)),
      (fun j ↦ y j - toEuclideanLin S.C (toEuclideanLin (S.A ^ j) (x 0)))) ∈ S.behaviour := by
    refine LinearSystem.mem_behaviour.mpr fun j ↦ ⟨?_, ?_⟩
    · obtain ⟨hx, -⟩ := LinearSystem.mem_behaviour.mp h j
      simp only [hx, hpow, map_sub]
      abel
    · obtain ⟨-, hy⟩ := LinearSystem.mem_behaviour.mp h j
      simp only [hy, map_sub]
      abel
  -- `‖π_t w‖₂ ≤ (‖G‖_H∞ + 1) ‖P₁‖^{1/2} ‖x(0)‖`.
  have hw := LinearSystem.sum_norm_sq_le_of_storage hP₁ hγ₁ hdiss₁ hfree t
  have h0 : ∑ j ∈ Finset.range (t + 1), ‖(0 : EuclideanSpace 𝕜 (Fin m))‖ ^ 2 = 0 := by simp
  rw [h0, zero_add, pow_zero, toLpLin_one, LinearMap.id_apply] at hw
  have hV₁ : re ⟪x 0, toEuclideanLin P₁ (x 0)⟫_𝕜 ≤ ‖P₁‖ * ‖x 0‖ ^ 2 :=
    calc _ ≤ ‖x 0‖ * ‖toEuclideanLin P₁ (x 0)‖ := re_inner_le_norm _ _
      _ ≤ ‖x 0‖ * (‖P₁‖ * ‖x 0‖) :=
          mul_le_mul_of_nonneg_left (norm_toEuclideanLin_apply_le _ _) (norm_nonneg _)
      _ = ‖P₁‖ * ‖x 0‖ ^ 2 := by ring
  have hwt : truncNorm (fun j ↦ toEuclideanLin S.C (toEuclideanLin (S.A ^ j) (x 0))) t ≤
      ((hInfNorm S.complexify.transferFunction).toReal + 1) * √‖P₁‖ * ‖x 0‖ := by
    have hsq : ∑ j ∈ Finset.range (t + 1),
        ‖toEuclideanLin S.C (toEuclideanLin (S.A ^ j) (x 0))‖ ^ 2 ≤
          (((hInfNorm S.complexify.transferFunction).toReal + 1) * √‖P₁‖ * ‖x 0‖) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (norm_nonneg _)]
      calc _ ≤ ((hInfNorm S.complexify.transferFunction).toReal + 1) ^ 2 *
            re ⟪x 0, toEuclideanLin P₁ (x 0)⟫_𝕜 := hw
        _ ≤ ((hInfNorm S.complexify.transferFunction).toReal + 1) ^ 2 * (‖P₁‖ * ‖x 0‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hV₁ (sq_nonneg _)
        _ = _ := by ring
    calc _ ≤ √((((hInfNorm S.complexify.transferFunction).toReal + 1) * √‖P₁‖ * ‖x 0‖) ^ 2) :=
          Real.sqrt_le_sqrt hsq
      _ = _ := Real.sqrt_sq (mul_nonneg (mul_nonneg hγ₁.le (Real.sqrt_nonneg _)) (norm_nonneg _))
  -- `‖π_t (y − w)‖₂ ≤ γ ‖π_t u‖₂` for every `γ > ‖G‖_H∞`, hence for `γ = ‖G‖_H∞`.
  have hforcedγ : ∀ γ, (hInfNorm S.complexify.transferFunction).toReal < γ →
      truncNorm (fun j ↦ y j - toEuclideanLin S.C (toEuclideanLin (S.A ^ j) (x 0))) t ≤
        γ * truncNorm u t := by
    intro γ hγ
    obtain ⟨P, hP, hdiss⟩ := hstor γ hγ
    have h1 := LinearSystem.sum_norm_sq_le_of_storage hP (hγ₀.trans_lt hγ) hdiss hforced t
    have hx0 : x 0 - toEuclideanLin (S.A ^ 0) (x 0) = 0 := by
      rw [pow_zero, toLpLin_one, LinearMap.id_apply, sub_self]
    rw [hx0, map_zero, inner_zero_right, map_zero, add_zero] at h1
    rw [truncNorm, truncNorm, ← Real.sqrt_sq (hγ₀.trans_lt hγ).le,
      ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt h1
  have hforced₀ : truncNorm (fun j ↦ y j - toEuclideanLin S.C (toEuclideanLin (S.A ^ j) (x 0)))
      t ≤ (hInfNorm S.complexify.transferFunction).toReal * truncNorm u t := by
    have hlim : Tendsto (fun k : ℕ ↦
        ((hInfNorm S.complexify.transferFunction).toReal + 1 / ((k : ℝ) + 1)) * truncNorm u t)
        atTop (𝓝 ((hInfNorm S.complexify.transferFunction).toReal * truncNorm u t)) := by
      have h1 := ((tendsto_const_nhds : Tendsto
        (fun _ : ℕ ↦ (hInfNorm S.complexify.transferFunction).toReal) atTop
        (𝓝 (hInfNorm S.complexify.transferFunction).toReal)).add
        tendsto_one_div_add_atTop_nhds_zero_nat).mul_const (truncNorm u t)
      rw [add_zero] at h1
      exact h1
    exact ge_of_tendsto' hlim fun k ↦
      hforcedγ _ (lt_add_of_pos_right _ Nat.one_div_pos_of_nat)
  have hy : y = (fun j ↦ toEuclideanLin S.C (toEuclideanLin (S.A ^ j) (x 0))) +
      fun j ↦ y j - toEuclideanLin S.C (toEuclideanLin (S.A ^ j) (x 0)) := by
    funext j
    simp only [Pi.add_apply]
    abel
  calc truncNorm y t
      ≤ truncNorm (fun j ↦ toEuclideanLin S.C (toEuclideanLin (S.A ^ j) (x 0))) t +
          truncNorm (fun j ↦ y j - toEuclideanLin S.C (toEuclideanLin (S.A ^ j) (x 0))) t :=
        (congrArg (fun v ↦ truncNorm v t) hy).trans_le (truncNorm_add_le _ _ t)
    _ ≤ ((hInfNorm S.complexify.transferFunction).toReal + 1) * √‖P₁‖ * ‖x 0‖ +
          (hInfNorm S.complexify.transferFunction).toReal * truncNorm u t :=
        add_le_add hwt hforced₀
    _ ≤ (((hInfNorm S.complexify.transferFunction).toReal + 1) * √‖P₁‖ + 1) * ‖x 0‖ +
          (hInfNorm S.complexify.transferFunction).toReal * truncNorm u t := by
        linarith [norm_nonneg (x 0)]

end LureStability
