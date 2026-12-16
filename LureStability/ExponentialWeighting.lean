module

public import LureStability.ExponentialISS
public import LureStability.ScaledStorage
public import LureStability.SmallGain
public import LureStability.StateBound

/-!
# Exponential ISS by exponential weighting: Proposition 5.5.3 and Corollary 5.5.4

* Proposition 5.5.3 (p. 80), `BoundedRealLemma.isExpISS`: if `B_C(K, r) ⊆ S_C(G)` and
  `‖f(ξ) − Kξ‖ ≤ (r − δ)‖ξ‖` for some `δ > 0` and all `ξ`, then `(A, B, C, D, f)` is
  exponentially ISS.
* Corollary 5.5.4 (p. 82), `BoundedRealLemma.isExpISS_of_smallGain`: the case `K = 0`, for a
  stabilizable and detectable system with `‖G‖_H∞ sup_{ξ ≠ 0} ‖f(ξ)‖/‖ξ‖ < 1`.

Both come from `BoundedRealLemma.isExpISS_of_loopShift`, which follows the thesis's proof.
Lemma 3.2.7 gives `A_K` Schur stable and `‖G^K‖_H∞ ≤ 1/r`. Pick `γ` with
`1/r < γ < 1/(r − δ)`. As `A_K` is Schur stable, `G^K` is continuous on `|w| ≥ ρ₁` for some
`ρ₁ < 1`, and `G^K(w) → D^K` as `|w| → ∞`. So the points `|w| ≥ ρ₁` with `‖G^K(w)‖ ≥ γ` form a
compact set, which misses `|w| ≥ 1`. This gives `ρ < 1` with `‖G^K(w)‖ < γ` for all `|w| > ρ`
(`LinearSystem.exists_norm_transferFunction_lt`). Taking `ρ` above the moduli of the
eigenvalues of `A_K` as well makes `sA_K` Schur stable for `s := 1/ρ`. The thesis asserts that
the weighted system `(sA_K, sB_K, C_K, D_K)` is stabilizable and detectable, which needs this.

Its transfer function is `z ↦ G^K(z/s)`, and it has the weighted trajectory
`(sᵗ(f(y(t)) − Ky(t) + d(t)), sᵗx(t), sᵗy(t))` (`LinearSystem.mem_behaviour_scaleState`).
Lemma 5.5.2 and `‖f(ξ) − Kξ‖ ≤ (r − δ)‖ξ‖` bound `‖π_t (sᵗy)‖₂` by `‖x(0)‖` and `sᵗ‖d‖∞`. The
thesis then bounds `sᵗx(t)` by the variation of constants formula and Hölder's inequality. Lean
uses the estimate of Lemma 3.2.3 for the Schur stable `sA_K` instead
(`LinearSystem.norm_state_le_of_schurStable`). It bounds `‖sᵗx(t)‖` by `‖x(0)‖` and the largest
input up to time `t`. Dividing by `sᵗ` gives the estimate of Definition 5.5.1 with `a := ρ`.

Lean states Proposition 5.5.3 without the hypothesis that `(A, B, C, D)` is stabilizable and
detectable. Lean's `S_C(G)` asks `A_K` to be Schur stable, and that already makes the system
stabilizable and detectable. Corollary 5.5.4 uses the hypothesis to make `A` Schur stable
(`BoundedRealLemma.schurStable_of_ne_top`).
-/

@[expose] public section

open Filter Matrix RCLike Topology
open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator ENNReal

namespace LureStability

variable {𝕜 : Type*} [RCLike 𝕜] {m n p : ℕ}

/-- `‖sʲv‖ = sʲ‖v‖` for real `s ≥ 0`. -/
theorem norm_ofReal_pow_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {s : ℝ}
    (hs : 0 ≤ s) (j : ℕ) (v : E) : ‖(s : 𝕜) ^ j • v‖ = s ^ j * ‖v‖ := by
  rw [norm_smul, norm_pow, RCLike.norm_ofReal, abs_of_nonneg hs]

/-- `‖u(t)‖ ≤ ‖π_t u‖₂`. -/
theorem norm_le_truncNorm {E : Type*} [SeminormedAddCommGroup E] (u : ℕ → E) (t : ℕ) :
    ‖u t‖ ≤ truncNorm u t := by
  have h : ‖u t‖ ^ 2 ≤ ∑ j ∈ Finset.range (t + 1), ‖u j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j ↦ ‖u j‖ ^ 2) (fun j _ ↦ sq_nonneg _)
      (Finset.self_mem_range_succ t)
  calc ‖u t‖ = √(‖u t‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ truncNorm u t := Real.sqrt_le_sqrt h

/-- If `‖u(j)‖ ≤ c‖v(j)‖` for all `j`, with `c ≥ 0`, then `‖π_t u‖₂ ≤ c‖π_t v‖₂`. -/
theorem truncNorm_le_of_norm_le {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {u : ℕ → E} {v : ℕ → F} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ j, ‖u j‖ ≤ c * ‖v j‖) (t : ℕ) : truncNorm u t ≤ c * truncNorm v t := by
  have hsq : ∑ j ∈ Finset.range (t + 1), ‖u j‖ ^ 2 ≤
      c ^ 2 * ∑ j ∈ Finset.range (t + 1), ‖v j‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦
      (pow_le_pow_left₀ (norm_nonneg _) (h j) 2).trans_eq (mul_pow c ‖v j‖ 2)
  calc truncNorm u t ≤ √(c ^ 2 * ∑ j ∈ Finset.range (t + 1), ‖v j‖ ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = c * truncNorm v t := by rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc, truncNorm]

/-- For `s > 1` and `‖w(j)‖ ≤ sʲM` for all `j`: `‖π_t w‖₂ ≤ sᵗ (s²/(s² − 1))^{1/2} M`. -/
theorem truncNorm_le_of_norm_le_pow {E : Type*} [SeminormedAddCommGroup E] {w : ℕ → E}
    {s M : ℝ} (hs : 1 < s) (hM : 0 ≤ M) (hw : ∀ j, ‖w j‖ ≤ s ^ j * M) (t : ℕ) :
    truncNorm w t ≤ s ^ t * (√(s ^ 2 / (s ^ 2 - 1)) * M) := by
  have hs0 : 0 < s := one_pos.trans hs
  have hs2 : 0 < s ^ 2 - 1 := by nlinarith
  have hgeom : ∑ j ∈ Finset.range (t + 1), (s ^ 2) ^ j ≤
      (s ^ t) ^ 2 * (s ^ 2 / (s ^ 2 - 1)) := by
    rw [geom_sum_eq (sub_pos.mp hs2).ne', div_le_iff₀ hs2, mul_assoc,
      div_mul_cancel₀ _ hs2.ne']
    have h : (s ^ t) ^ 2 * s ^ 2 = (s ^ 2) ^ (t + 1) := by ring
    linarith
  have hsq : ∑ j ∈ Finset.range (t + 1), ‖w j‖ ^ 2 ≤
      (s ^ t * (√(s ^ 2 / (s ^ 2 - 1)) * M)) ^ 2 :=
    calc ∑ j ∈ Finset.range (t + 1), ‖w j‖ ^ 2
        ≤ ∑ j ∈ Finset.range (t + 1), M ^ 2 * (s ^ 2) ^ j :=
          Finset.sum_le_sum fun j _ ↦
            (pow_le_pow_left₀ (norm_nonneg _) (hw j) 2).trans_eq (by ring)
      _ = M ^ 2 * ∑ j ∈ Finset.range (t + 1), (s ^ 2) ^ j := by rw [Finset.mul_sum]
      _ ≤ M ^ 2 * ((s ^ t) ^ 2 * (s ^ 2 / (s ^ 2 - 1))) :=
          mul_le_mul_of_nonneg_left hgeom (sq_nonneg M)
      _ = (s ^ t * (√(s ^ 2 / (s ^ 2 - 1)) * M)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (sq_nonneg s) hs2.le)]
          ring
  calc truncNorm w t ≤ √((s ^ t * (√(s ^ 2 / (s ^ 2 - 1)) * M)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = s ^ t * (√(s ^ 2 / (s ^ 2 - 1)) * M) :=
        Real.sqrt_sq (mul_nonneg (pow_nonneg hs0.le t) (mul_nonneg (Real.sqrt_nonneg _) hM))

namespace LinearSystem

/-- Scaling the state commutes with complexification. -/
theorem complexify_scaleState (S : LinearSystem 𝕜 m n p) (c : 𝕜) :
    (S.scaleState c).complexify = S.complexify.scaleState (toComplex 𝕜 c) := by
  have hA : (S.scaleState c).complexify.A = (S.complexify.scaleState (toComplex 𝕜 c)).A := by
    change (c • S.A).map (toComplex 𝕜) = toComplex 𝕜 c • S.A.map (toComplex 𝕜)
    exact Matrix.map_smul' _ c S.A (map_mul (toComplex 𝕜))
  have hB : (S.scaleState c).complexify.B = (S.complexify.scaleState (toComplex 𝕜 c)).B := by
    change (c • S.B).map (toComplex 𝕜) = toComplex 𝕜 c • S.B.map (toComplex 𝕜)
    exact Matrix.map_smul' _ c S.B (map_mul (toComplex 𝕜))
  refine ext_of_step fun _ _ _ _ h ↦ ?_
  rwa [← hA, ← hB]

/-- Exponential weighting: if `(u, x, y)` is a trajectory of `(A, B, C, D)`, then
`(cᵗu(t), cᵗx(t), cᵗy(t))` is a trajectory of `(cA, cB, C, D)`. -/
theorem mem_behaviour_scaleState {S : LinearSystem 𝕜 m n p} (c : 𝕜)
    {u : ℕ → EuclideanSpace 𝕜 (Fin m)} {x : ℕ → EuclideanSpace 𝕜 (Fin n)}
    {y : ℕ → EuclideanSpace 𝕜 (Fin p)} (h : (u, x, y) ∈ S.behaviour) :
    ((fun t ↦ c ^ t • u t), (fun t ↦ c ^ t • x t), (fun t ↦ c ^ t • y t)) ∈
      (S.scaleState c).behaviour := by
  refine mem_behaviour.mpr fun t ↦ ?_
  obtain ⟨hx, hy⟩ := mem_behaviour.mp h t
  refine ⟨?_, ?_⟩
  · simp only [hx, scaleState_A, scaleState_B, map_smul, LinearMap.smul_apply, smul_add,
      smul_smul, pow_succ, mul_comm]
  · simp only [hy, scaleState_C, scaleState_D, map_smul, smul_add]

variable (T : LinearSystem ℂ m n p)

/-- A margin beyond the unit circle. Let `A` be Schur stable and `‖G(z)‖ ≤ c` for all `|z| > 1`.
Then every `γ > c` has some `ρ ∈ (0, 1)` above the moduli of the eigenvalues of `A` with
`‖G(w)‖ < γ` for all `|w| > ρ`. Here `G` is continuous on `|w| ≥ ρ₁` for some `ρ₁ < 1`, and
`G(w) → D` as `|w| → ∞`. So the points `|w| ≥ ρ₁` with `‖G(w)‖ ≥ γ` form a compact set, which
misses `|w| ≥ 1`. -/
theorem exists_norm_transferFunction_lt (hA : SchurStable T.A) {c γ : ℝ}
    (hG : ∀ z : ℂ, 1 < ‖z‖ → ‖T.transferFunction z‖ ≤ c) (hγ : c < γ) :
    ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, (∀ μ ∈ spectrum ℂ T.A, ‖μ‖ < ρ) ∧
      ∀ w : ℂ, ρ < ‖w‖ → ‖T.transferFunction w‖ < γ := by
  obtain ⟨ρ₁, ⟨hρ₁0, hρ₁1⟩, hρ₁A⟩ :
      ∃ ρ₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ μ ∈ spectrum ℂ T.A, ‖μ‖ < ρ₁ := by
    rcases (spectrum ℂ T.A).eq_empty_or_nonempty with h | h
    · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun μ hμ ↦ ?_⟩
      rw [h] at hμ
      exact absurd hμ (Set.notMem_empty μ)
    · obtain ⟨μ, hμ, hmax⟩ :=
        Set.exists_max_image _ (fun z : ℂ ↦ ‖z‖) (Matrix.finite_spectrum _) h
      have hμ1 : ‖μ‖ < 1 :=
        not_le.mp fun h1 ↦ schurStable_iff_det.mp hA μ h1 (mem_spectrum_iff_det.mp hμ)
      exact ⟨(1 + ‖μ‖) / 2, ⟨by positivity, by linarith⟩, fun ν hν ↦ by linarith [hmax ν hν]⟩
  have hcont : ContinuousOn T.transferFunction {w : ℂ | ρ₁ ≤ ‖w‖} := fun w hw ↦
    (T.continuousAt_transferFunction (isUnit_iff_ne_zero.mpr fun h0 ↦
      lt_irrefl _ ((hρ₁A w (mem_spectrum_iff_det.mpr h0)).trans_le hw))).continuousWithinAt
  have hFc : IsClosed ({w : ℂ | ρ₁ ≤ ‖w‖} ∩ (fun w ↦ ‖T.transferFunction w‖) ⁻¹' Set.Ici γ) :=
    hcont.norm.preimage_isClosed_of_isClosed (isClosed_le continuous_const continuous_norm)
      isClosed_Ici
  have hev : ∀ᶠ w in Bornology.cobounded ℂ, ‖T.transferFunction w‖ < γ :=
    T.tendsto_transferFunction_cobounded.norm.eventually
      (gt_mem_nhds ((T.norm_D_le hG).trans_lt hγ))
  have hFb : Bornology.IsBounded
      ({w : ℂ | ρ₁ ≤ ‖w‖} ∩ (fun w ↦ ‖T.transferFunction w‖) ⁻¹' Set.Ici γ) := by
    refine (Bornology.isBounded_compl_iff.mpr (Bornology.isCobounded_def.mpr hev)).subset ?_
    intro w hw
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
    exact hw.2
  rcases ({w : ℂ | ρ₁ ≤ ‖w‖} ∩
      (fun w ↦ ‖T.transferFunction w‖) ⁻¹' Set.Ici γ).eq_empty_or_nonempty with he | hne
  · refine ⟨ρ₁, ⟨hρ₁0, hρ₁1⟩, hρ₁A, fun w hw ↦ not_le.mp fun hγw ↦ ?_⟩
    have hmem : w ∈ {w : ℂ | ρ₁ ≤ ‖w‖} ∩ (fun w ↦ ‖T.transferFunction w‖) ⁻¹' Set.Ici γ :=
      ⟨hw.le, hγw⟩
    rw [he] at hmem
    exact Set.notMem_empty w hmem
  · obtain ⟨w₀, hw₀, hmax⟩ :=
      (Metric.isCompact_of_isClosed_isBounded hFc hFb).exists_isMaxOn hne
        continuous_norm.continuousOn
    have hw₀1 : ‖w₀‖ < 1 := not_le.mp fun h1 ↦
      not_le.mpr ((T.norm_transferFunction_le_of_one_le hG h1).trans_lt hγ) hw₀.2
    refine ⟨max ρ₁ ‖w₀‖, ⟨lt_max_of_lt_left hρ₁0, max_lt hρ₁1 hw₀1⟩,
      fun μ hμ ↦ lt_max_of_lt_left (hρ₁A μ hμ), fun w hw ↦ not_le.mp fun hγw ↦ ?_⟩
    have hmem : w ∈ {w : ℂ | ρ₁ ≤ ‖w‖} ∩ (fun w ↦ ‖T.transferFunction w‖) ⁻¹' Set.Ici γ :=
      ⟨(le_max_left _ _).trans hw.le, hγw⟩
    exact not_le.mpr ((le_max_right _ _).trans_lt hw) (isMaxOn_iff.mp hmax w hmem)

end LinearSystem

/-- The core of Proposition 5.5.3, by exponential weighting. Let `K` be admissible, `A_K` Schur
stable, and `‖G^K(z)‖ ≤ c` for all `|z| > 1`. If `‖f(ξ) − Kξ‖ ≤ a‖ξ‖` for all `ξ`, where
`a > 0` and `ca < 1`, then `(A, B, C, D, f)` is exponentially ISS. -/
theorem BoundedRealLemma.isExpISS_of_loopShift (hBRL : BoundedRealLemma)
    {S : LinearSystem 𝕜 m n p} {K : Matrix (Fin m) (Fin p) 𝕜}
    (hK : K ∈ admissibleFeedback S.D) (hA : SchurStable (S.loopShift K).A) {c a : ℝ}
    (ha : 0 < a) (hca : c * a < 1)
    (hG : ∀ z : ℂ, 1 < ‖z‖ → ‖(S.loopShift K).complexify.transferFunction z‖ ≤ c)
    {f : EuclideanSpace 𝕜 (Fin p) → EuclideanSpace 𝕜 (Fin m)}
    (hf : ∀ ξ, ‖f ξ - toEuclideanLin K ξ‖ ≤ a * ‖ξ‖) :
    S.IsExpISS f := by
  -- `γ ∈ (c, 1/a)`, and `ρ < 1` with `‖G^K(w)‖ < γ` for all `|w| > ρ`.
  obtain ⟨γ, hcγ, hγa⟩ := exists_between ((lt_div_iff₀ ha).mpr hca)
  have hγa' : γ * a < 1 := (lt_div_iff₀ ha).mp hγa
  have hγ0 : 0 ≤ γ :=
    ((norm_nonneg _).trans (hG 2 (by rw [Complex.norm_two]; norm_num))).trans hcγ.le
  obtain ⟨ρ, ⟨hρ0, hρ1⟩, hρA, hρG⟩ := (S.loopShift K).complexify.exists_norm_transferFunction_lt
    (schurStable_map_toComplex.mpr hA) hG hcγ
  -- The weighted system `T := (sA_K, sB_K, C_K, D_K)` with `s := 1/ρ`.
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = ρ⁻¹ := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact inv_pos.mpr hρ0
  have hs1 : 1 < s := by rw [hs]; exact (one_lt_inv₀ hρ0).mpr hρ1
  have hsc : toComplex 𝕜 (s : 𝕜) = (ρ : ℂ)⁻¹ := by
    rw [toComplex_apply, RCLike.ofReal_re, RCLike.ofReal_im, Complex.ofReal_zero, zero_mul,
      add_zero, hs, Complex.ofReal_inv]
  obtain ⟨T, hT⟩ : ∃ T : LinearSystem 𝕜 m n p, T = (S.loopShift K).scaleState (s : 𝕜) :=
    ⟨_, rfl⟩
  have hTc : T.complexify = (S.loopShift K).complexify.scaleState (ρ : ℂ)⁻¹ := by
    rw [hT, LinearSystem.complexify_scaleState, hsc]
  have hTA : SchurStable T.A := by
    refine schurStable_map_toComplex.mp ?_
    change SchurStable T.complexify.A
    rw [hTc, LinearSystem.scaleState_A]
    exact schurStable_inv_smul hρ0 hρA
  have hTG : ∀ z : ℂ, 1 < ‖z‖ → ‖T.complexify.transferFunction z‖ ≤ γ := fun z hz ↦ by
    rw [hTc, LinearSystem.transferFunction_scaleState _
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr hρ0.ne')), inv_inv]
    refine (hρG _ ?_).le
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
    linarith [mul_lt_mul_of_pos_left hz hρ0]
  have hTH : hInfNorm T.complexify.transferFunction ≤ ENNReal.ofReal γ :=
    (hInfNorm_le_ofReal_iff hγ0).mpr hTG
  have hTS : T.Stabilizable := ⟨0, by rwa [Matrix.mul_zero, add_zero]⟩
  have hTD : T.Detectable :=
    LinearSystem.detectable_iff.mpr ⟨0, by rwa [Matrix.zero_mul, add_zero]⟩
  -- Lemma 5.5.2 for `T`, and the estimate of Lemma 3.2.3 for its Schur stable `sA_K`.
  obtain ⟨c₁, hc₁, hl2⟩ :=
    hBRL.exists_truncNorm_le T hTS hTD (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hTH)
  obtain ⟨c₀, hc₀, a₀, ⟨ha₀0, ha₀1⟩, hstate⟩ := T.norm_state_le_of_schurStable hTA
  have hg0 : 0 ≤ (hInfNorm T.complexify.transferFunction).toReal := ENNReal.toReal_nonneg
  have hgγ : (hInfNorm T.complexify.transferFunction).toReal ≤ γ :=
    ENNReal.toReal_le_of_le_ofReal hγ0 hTH
  generalize (hInfNorm T.complexify.transferFunction).toReal = g at hl2 hg0 hgγ
  have hga : g * a < 1 := (mul_le_mul_of_nonneg_right hgγ ha.le).trans_lt hγa'
  obtain ⟨k, hk0, hk⟩ : ∃ k : ℝ, 0 < k ∧ k * (1 - g * a) = 1 :=
    ⟨(1 - g * a)⁻¹, inv_pos.mpr (sub_pos.mpr hga), inv_mul_cancel₀ (sub_pos.mpr hga).ne'⟩
  obtain ⟨c₈, hc₈0, hc₈⟩ : ∃ c₈ : ℝ, 0 ≤ c₈ ∧ c₈ = √(s ^ 2 / (s ^ 2 - 1)) :=
    ⟨_, Real.sqrt_nonneg _, rfl⟩
  refine ⟨c₀ * (1 + a * k * c₁), c₀ * (a * k * g * c₈ + 1),
    mul_pos hc₀ (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (mul_nonneg ha.le hk0.le) hc₁.le)),
    mul_pos hc₀ (add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg (mul_nonneg ha.le hk0.le) hg0) hc₈0) one_pos),
    ρ, ⟨hρ0, hρ1⟩, fun d x y hxy hbdd t ↦ ?_⟩
  have hdM : ∀ j, ‖d j‖ ≤ ⨆ t, ‖d t‖ := fun j ↦ le_ciSup hbdd j
  have hM0 : 0 ≤ ⨆ t, ‖d t‖ := (norm_nonneg _).trans (hdM 0)
  generalize (⨆ t, ‖d t‖) = M at hdM hM0 ⊢
  -- The weighted trajectory `(sᵗ(f(y(t)) − Ky(t) + d(t)), sᵗx(t), sᵗy(t))` of `T`.
  have hu : (fun t ↦ f (y t) + d t - toEuclideanLin K (y t), x, y) ∈
      (S.loopShift K).behaviour :=
    (S.mem_behaviour_loopShift_iff hK (f ∘ y + d) x y).mp hxy
  have hw := LinearSystem.mem_behaviour_scaleState (s : 𝕜) hu
  rw [← hT] at hw
  have hsplit : ∀ i, (s : 𝕜) ^ i • (f (y i) + d i - toEuclideanLin K (y i)) =
      (s : 𝕜) ^ i • (f (y i) - toEuclideanLin K (y i)) + (s : 𝕜) ^ i • d i := fun i ↦ by
    rw [← smul_add, sub_add_eq_add_sub]
  have hsplit' : (fun i ↦ (s : 𝕜) ^ i • (f (y i) + d i - toEuclideanLin K (y i))) =
      (fun i ↦ (s : 𝕜) ^ i • (f (y i) - toEuclideanLin K (y i))) +
        fun i ↦ (s : 𝕜) ^ i • d i :=
    funext hsplit
  have hes : ∀ i, ‖(s : 𝕜) ^ i • (f (y i) - toEuclideanLin K (y i))‖ ≤
      a * ‖(s : 𝕜) ^ i • y i‖ := fun i ↦ by
    rw [norm_ofReal_pow_smul hs0.le, norm_ofReal_pow_smul hs0.le, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hf (y i)) (pow_nonneg hs0.le i)
  have hds : ∀ i, ‖(s : 𝕜) ^ i • d i‖ ≤ s ^ i * M := fun i ↦ by
    rw [norm_ofReal_pow_smul hs0.le]
    exact mul_le_mul_of_nonneg_left (hdM i) (pow_nonneg hs0.le i)
  have hx0 : (s : 𝕜) ^ 0 • x 0 = x 0 := by rw [pow_zero, one_smul]
  -- (5.5.3): `‖π_j (sⁱy(i))‖₂ ≤ k(c₁‖x(0)‖ + g sʲ c₈ M)`, where `k := 1/(1 − ga)`.
  have hY : ∀ j, truncNorm (fun i ↦ (s : 𝕜) ^ i • y i) j ≤
      k * (c₁ * ‖x 0‖ + g * (s ^ j * (c₈ * M))) := by
    intro j
    have h1 := hl2 _ _ _ hw j
    rw [hx0] at h1
    have h2 : truncNorm (fun i ↦ (s : 𝕜) ^ i • (f (y i) + d i - toEuclideanLin K (y i))) j ≤
        a * truncNorm (fun i ↦ (s : 𝕜) ^ i • y i) j + s ^ j * (c₈ * M) := by
      rw [hsplit', hc₈]
      exact (truncNorm_add_le _ _ j).trans (add_le_add (truncNorm_le_of_norm_le ha.le hes j)
        (truncNorm_le_of_norm_le_pow hs1 hM0 hds j))
    have h3 := mul_le_mul_of_nonneg_left h2 hg0
    have h4 : (1 - g * a) * truncNorm (fun i ↦ (s : 𝕜) ^ i • y i) j ≤
        c₁ * ‖x 0‖ + g * (s ^ j * (c₈ * M)) := by linarith
    calc truncNorm (fun i ↦ (s : 𝕜) ^ i • y i) j
        = k * ((1 - g * a) * truncNorm (fun i ↦ (s : 𝕜) ^ i • y i) j) := by
          rw [← mul_assoc, hk, one_mul]
      _ ≤ k * (c₁ * ‖x 0‖ + g * (s ^ j * (c₈ * M))) := mul_le_mul_of_nonneg_left h4 hk0.le
  -- The inputs of `T` up to time `t`.
  have hU : ∀ i ≤ t, ‖(s : 𝕜) ^ i • (f (y i) + d i - toEuclideanLin K (y i))‖ ≤
      a * k * c₁ * ‖x 0‖ + (a * k * g * c₈ + 1) * (s ^ t * M) := by
    intro i hi
    have hsi : s ^ i ≤ s ^ t := pow_le_pow_right₀ hs1.le hi
    have h1 : ‖(s : 𝕜) ^ i • (f (y i) + d i - toEuclideanLin K (y i))‖ ≤
        a * ‖(s : 𝕜) ^ i • y i‖ + s ^ i * M := by
      rw [hsplit i]
      exact (norm_add_le _ _).trans (add_le_add (hes i) (hds i))
    have h2 : a * ‖(s : 𝕜) ^ i • y i‖ ≤ a * (k * (c₁ * ‖x 0‖ + g * (s ^ i * (c₈ * M)))) :=
      mul_le_mul_of_nonneg_left ((norm_le_truncNorm _ i).trans (hY i)) ha.le
    have h3 : a * k * g * c₈ * (s ^ i * M) ≤ a * k * g * c₈ * (s ^ t * M) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsi hM0)
        (mul_nonneg (mul_nonneg (mul_nonneg ha.le hk0.le) hg0) hc₈0)
    have h4 : s ^ i * M ≤ s ^ t * M := mul_le_mul_of_nonneg_right hsi hM0
    have h5 : a * (k * (c₁ * ‖x 0‖ + g * (s ^ i * (c₈ * M)))) =
        a * k * c₁ * ‖x 0‖ + a * k * g * c₈ * (s ^ i * M) := by ring
    linarith
  -- The estimate of Lemma 3.2.3 bounds `‖sᵗx(t)‖`; divide by `sᵗ`.
  have hsup : (Finset.range (t + 1)).sup' Finset.nonempty_range_add_one
      (fun i ↦ ‖(s : 𝕜) ^ i • (f (y i) + d i - toEuclideanLin K (y i))‖) ≤
        a * k * c₁ * ‖x 0‖ + (a * k * g * c₈ + 1) * (s ^ t * M) :=
    Finset.sup'_le _ _ fun i hi ↦ hU i (Nat.lt_add_one_iff.mp (Finset.mem_range.mp hi))
  have hx := hstate _ _ _ hw t
  rw [hx0, norm_ofReal_pow_smul hs0.le] at hx
  have hmain : s ^ t * ‖x t‖ ≤
      c₀ * (1 + a * k * c₁) * ‖x 0‖ + c₀ * (a * k * g * c₈ + 1) * (s ^ t * M) := by
    have h1 : c₀ * a₀ ^ t * ‖x 0‖ ≤ c₀ * ‖x 0‖ :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hc₀.le (pow_le_one₀ ha₀0.le ha₀1.le))
        (norm_nonneg _)
    have h2 := mul_le_mul_of_nonneg_left hsup hc₀.le
    linarith
  have hρs : ρ ^ t * s ^ t = 1 := by rw [← mul_pow, hs, mul_inv_cancel₀ hρ0.ne', one_pow]
  calc ‖x t‖ = ρ ^ t * (s ^ t * ‖x t‖) := by rw [← mul_assoc, hρs, one_mul]
    _ ≤ ρ ^ t * (c₀ * (1 + a * k * c₁) * ‖x 0‖ + c₀ * (a * k * g * c₈ + 1) * (s ^ t * M)) :=
        mul_le_mul_of_nonneg_left hmain (pow_nonneg hρ0.le t)
    _ = c₀ * (1 + a * k * c₁) * ρ ^ t * ‖x 0‖ + c₀ * (a * k * g * c₈ + 1) * M := by
        linear_combination (c₀ * (a * k * g * c₈ + 1) * M) * hρs

/-- Proposition 5.5.3: if `B_C(K, r) ⊆ S_C(G)` and `‖f(ξ) − Kξ‖ ≤ (r − δ)‖ξ‖` for some `δ > 0`
and all `ξ`, then `(A, B, C, D, f)` is exponentially ISS. -/
theorem BoundedRealLemma.isExpISS (hBRL : BoundedRealLemma) {S : LinearSystem 𝕜 m n p}
    {K : Matrix (Fin m) (Fin p) 𝕜} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball (K.map (toComplex 𝕜)) r ⊆ S.stabilizingFeedback)
    {f : EuclideanSpace 𝕜 (Fin p) → EuclideanSpace 𝕜 (Fin m)}
    (hf : ∃ δ : ℝ, 0 < δ ∧ ∀ ξ, ‖f ξ - toEuclideanLin K ξ‖ ≤ (r - δ) * ‖ξ‖) :
    S.IsExpISS f := by
  obtain ⟨hKc, hG⟩ := (S.ball_subset_stabilizingFeedback_iff_hInfNorm_le _ hr).mp hball
  obtain ⟨hKadm, hKstab⟩ := LinearSystem.mem_stabilizingFeedback.mp hKc
  have hK : K ∈ admissibleFeedback S.D := mem_admissibleFeedback_of_map hKadm
  rw [← S.complexify_loopShift hK] at hG hKstab
  obtain ⟨δ, hδ, hfδ⟩ := hf
  -- Replace `δ` by `min(δ, r/2)`, so that `r − δ > 0`.
  have hδ' : 0 < min δ (r / 2) := lt_min hδ (half_pos hr)
  have ha : 0 < r - min δ (r / 2) := by linarith [min_le_right δ (r / 2)]
  have hca : 1 / r * (r - min δ (r / 2)) < 1 := by
    rw [one_div, inv_mul_eq_div, div_lt_one hr]
    linarith
  exact hBRL.isExpISS_of_loopShift hK (schurStable_map_toComplex.mp hKstab) ha hca
    ((hInfNorm_le_ofReal_iff (one_div_pos.mpr hr).le).mp hG) fun ξ ↦ (hfδ ξ).trans
      (mul_le_mul_of_nonneg_right (by linarith [min_le_left δ (r / 2)]) (norm_nonneg ξ))

/-- Corollary 5.5.4: for a stabilizable and detectable system with `‖G‖_H∞ < ∞`, if
`‖G‖_H∞ γ < 1` for some `γ` with `‖f(ξ)‖ ≤ γ‖ξ‖` for all `ξ`, then `(A, B, C, D, f)` is
exponentially ISS. -/
theorem BoundedRealLemma.isExpISS_of_smallGain (hBRL : BoundedRealLemma)
    {S : LinearSystem 𝕜 m n p} (hS : S.Stabilizable) (hD : S.Detectable)
    (hG : hInfNorm S.complexify.transferFunction ≠ ⊤)
    {f : EuclideanSpace 𝕜 (Fin p) → EuclideanSpace 𝕜 (Fin m)}
    (hf : ∃ γ : ℝ, (hInfNorm S.complexify.transferFunction).toReal * γ < 1 ∧
      ∀ ξ, ‖f ξ‖ ≤ γ * ‖ξ‖) :
    S.IsExpISS f := by
  have hA := hBRL.schurStable_of_ne_top S hS hD hG
  obtain ⟨γ, hgγ, hγ⟩ := hf
  have hg0 : 0 ≤ (hInfNorm S.complexify.transferFunction).toReal := ENNReal.toReal_nonneg
  have hle := (hInfNorm_le_ofReal_iff hg0).mp (ENNReal.ofReal_toReal hG).ge
  generalize (hInfNorm S.complexify.transferFunction).toReal = g at hgγ hg0 hle
  have hK : (0 : Matrix (Fin m) (Fin p) 𝕜) ∈ admissibleFeedback S.D := by
    rw [mem_admissibleFeedback, Matrix.mul_zero, sub_zero, det_one]
    exact one_ne_zero
  have hA0 : SchurStable (S.loopShift 0).A := by rwa [S.loopShift_zero]
  have hG0 : ∀ z : ℂ, 1 < ‖z‖ → ‖(S.loopShift 0).complexify.transferFunction z‖ ≤ g := by
    rwa [S.loopShift_zero]
  -- `a := max(γ, 1/(g + 1))` is positive, and `ga < 1`.
  have ha : 0 < max γ (1 / (g + 1)) := lt_max_of_lt_right (one_div_pos.mpr (by linarith))
  have hca : g * max γ (1 / (g + 1)) < 1 := by
    rw [mul_max_of_nonneg _ _ hg0]
    refine max_lt hgγ ?_
    rw [mul_one_div, div_lt_one (by linarith)]
    linarith
  refine hBRL.isExpISS_of_loopShift hK hA0 ha hca hG0 fun ξ ↦ ?_
  rw [map_zero, LinearMap.zero_apply, sub_zero]
  exact (hγ ξ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg ξ))

end LureStability
