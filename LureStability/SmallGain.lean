module

public import LureStability.FeedthroughNorm
public import LureStability.MainResults

/-!
# Corollaries of the Aizerman version of the circle criterion and of Theorem 5.3.1

Corollary 4.2.2 (p. 46) and Corollary 5.3.2 (p. 72) take `K = 0` and `r := ‖G‖_H∞⁻¹` in
Proposition 4.2.1 and Theorem 5.3.1. Corollary 4.2.5 (p. 49) drops the assumption
`‖D^K‖ < 1/r` of Proposition 4.2.1 in exchange for `‖G^K(z₀)‖ < ‖G^K‖_H∞`.

Three points need more than the thesis's one-line derivations.

* For `K = 0` the certificate needs `A` to be Schur stable. The thesis gets this from
  `G ∈ H∞` through Lemma 3.2.2, a cited result. Here it comes from the bounded real lemma
  (`BoundedRealLemma.schurStable_of_ne_top`). An eigenvector `v` of `A` for an eigenvalue
  `|λ| ≥ 1` gives `(|λ|² − 1) V(v) ≤ −ρ²‖Cv‖²`, so `Cv = 0`. Then `v` is an eigenvector of
  `A + HC` for every `H`, which contradicts detectability.
* Finding F16: parts (a) and (b) of Corollary 4.2.2 assume `‖D‖ sup ‖f(ξ)‖/‖ξ‖ < 1`, where
  Proposition 4.2.1 needs `‖D‖ < ‖G‖_H∞`. When `‖D‖ = ‖G‖_H∞`, the assumption forces
  `sup ‖f(ξ)‖/‖ξ‖ < ‖G‖_H∞⁻¹`, and part (c) gives global exponential stability.
* Finding F17: Corollary 4.2.5 assumes that `g` is not constant, but `|g^k(z₀)| < ‖g^k‖_H∞`
  already rules out `|g^k| ≡ 1/r` on `|z| > 1`, by continuity at `z₀`. That is all Lemma 4.2.4
  needs, so Lean omits the assumption, and the argument works for any number of inputs and
  outputs.
-/

@[expose] public section

open Filter Matrix RCLike Topology
open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator NNReal

namespace LureStability

variable {𝕜 : Type*} [RCLike 𝕜] {m n p : ℕ}

namespace LinearSystem

/-- Loop shifting by `K = 0` changes nothing. -/
theorem loopShift_zero (S : LinearSystem 𝕜 m n p) : S.loopShift 0 = S := by
  refine ext_of_step fun _ _ _ _ h ↦ ?_
  simpa only [loopShift_A, loopShift_B, loopShift_C, loopShift_D, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, sub_zero, inv_one, Matrix.one_mul] using h

/-- Global exponential stability implies global asymptotic stability. -/
theorem IsGloballyExponentiallyStable.isGloballyAsymptoticallyStable
    {S : LinearSystem 𝕜 m n p} {f : EuclideanSpace 𝕜 (Fin p) → EuclideanSpace 𝕜 (Fin m)}
    (h : S.IsGloballyExponentiallyStable f) : S.IsGloballyAsymptoticallyStable f := by
  obtain ⟨hGS, c, -, a, ⟨ha0, ha1⟩, hb⟩ := h
  refine ⟨hGS, fun x y hxy ↦ ?_⟩
  have hlim : Tendsto (fun t : ℕ ↦ c * a ^ t * ‖x 0‖) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one ha0.le ha1).const_mul c).mul_const ‖x 0‖
  exact ⟨squeeze_zero_norm (fun t ↦ (hb x y hxy t).1) hlim,
    squeeze_zero_norm (fun t ↦ (hb x y hxy t).2) hlim⟩

variable (T : LinearSystem ℂ m n p)

/-- For Schur stable `A` and `|z| = 1`, `G((1 + 1/(k + 1))z) → G(z)` as `k → ∞`. -/
theorem tendsto_transferFunction_of_norm_eq_one (hA : SchurStable T.A) {z : ℂ} (hz : ‖z‖ = 1) :
    Tendsto (fun k : ℕ ↦ T.transferFunction (((1 + 1 / ((k : ℝ) + 1) : ℝ) : ℂ) * z)) atTop
      (𝓝 (T.transferFunction z)) := by
  have hcont := T.continuousAt_transferFunction
    (isUnit_iff_ne_zero.mpr (schurStable_iff_det.mp hA z hz.ge))
  have hseq : Tendsto (fun k : ℕ ↦ ((1 + 1 / ((k : ℝ) + 1) : ℝ) : ℂ) * z) atTop (𝓝 z) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 + 1 / ((k : ℝ) + 1) : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)
    have h2 := ((Complex.continuous_ofReal.tendsto 1).comp h1).mul_const z
    simpa using h2
  exact hcont.tendsto.comp hseq

theorem one_lt_norm_mul_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) (k : ℕ) :
    1 < ‖((1 + 1 / ((k : ℝ) + 1) : ℝ) : ℂ) * z‖ := by
  have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  rw [norm_mul, Complex.norm_real, hz, mul_one,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + 1 / ((k : ℝ) + 1))]
  linarith

/-- For Schur stable `A`, if `‖G(z)‖ = c` for all `|z| > 1`, then also for `|z| = 1`. -/
theorem norm_transferFunction_eq_of_norm_eq_one (hA : SchurStable T.A) {c : ℝ}
    (h : ∀ z : ℂ, 1 < ‖z‖ → ‖T.transferFunction z‖ = c) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖T.transferFunction z‖ = c :=
  tendsto_nhds_unique (T.tendsto_transferFunction_of_norm_eq_one hA hz).norm
    (tendsto_const_nhds.congr fun k ↦ (h _ (one_lt_norm_mul_of_norm_eq_one hz k)).symm)

end LinearSystem

/-- Part of Lemma 3.2.2, from the bounded real lemma: a stabilizable and detectable system with
`‖G‖_H∞ < ∞` has `A` Schur stable. -/
theorem BoundedRealLemma.schurStable_of_ne_top (hBRL : BoundedRealLemma)
    (S : LinearSystem 𝕜 m n p) (hS : S.Stabilizable) (hD : S.Detectable)
    (hG : hInfNorm S.complexify.transferFunction ≠ ⊤) : SchurStable S.A := by
  have hg0 : 0 ≤ (hInfNorm S.complexify.transferFunction).toReal := ENNReal.toReal_nonneg
  have hg : 0 < (hInfNorm S.complexify.transferFunction).toReal + 1 := by linarith
  have hle := (hInfNorm_le_ofReal_iff hg0).mp (ENNReal.ofReal_toReal hG).ge
  have hTT := S.complexify.complexify_complex
  -- Lemma 2.2.5 in its general form, with `ρ := 1/(‖G‖_H∞ + 1)` and `z₀ := 1`.
  obtain ⟨P, hP, -, hdiss⟩ := hBRL.exists_storage_of_le S.complexify hS.complexify hD.complexify
    (one_div_pos.mpr hg)
    (by
      rw [hTT, one_div_one_div]
      exact (ENNReal.ofReal_toReal hG).symm.le.trans
        (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)))
    ⟨1, norm_one, by
      rw [hTT, one_div_one_div]
      exact (S.complexify.norm_transferFunction_le_of_one_le hle norm_one.ge).trans_lt
        (lt_add_one _)⟩
  refine schurStable_map_toComplex.mp ?_
  change SchurStable S.complexify.A
  refine schurStable_iff_det.mpr fun z hz hdet ↦ ?_
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.mpr hdet
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hv
  -- The dissipation inequality at `ξ = v` and `u = 0` gives `Cv = 0`.
  have hAξ : toEuclideanLin S.complexify.A (WithLp.toLp 2 v) = z • WithLp.toLp 2 v := by
    rw [toLpLin_apply, WithLp.ofLp_toLp, ← hv, WithLp.toLp_smul]
  have hV : re ⟪z • WithLp.toLp 2 v, toEuclideanLin P (z • WithLp.toLp 2 v)⟫_ℂ =
      ‖z‖ ^ 2 * re ⟪WithLp.toLp 2 v, toEuclideanLin P (WithLp.toLp 2 v)⟫_ℂ := by
    rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc,
      ← Complex.normSq_eq_conj_mul_self, RCLike.re_to_complex, RCLike.re_to_complex,
      Complex.re_ofReal_mul, Complex.normSq_eq_norm_sq]
  have hVnn := (isPositive_toEuclideanLin_iff.mpr hP).re_inner_nonneg_right (WithLp.toLp 2 v)
  have h := hdiss (WithLp.toLp 2 v) 0
  rw [map_zero, add_zero, map_zero, add_zero, hAξ, hV, norm_zero] at h
  have hz2 : 1 ≤ ‖z‖ ^ 2 := one_le_pow₀ hz
  have hsq : ‖toEuclideanLin S.complexify.C (WithLp.toLp 2 v)‖ ^ 2 ≤ 0 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hz2) hVnn, pow_pos (one_div_pos.mpr hg) 2]
  have hCv : S.complexify.C *ᵥ v = 0 := by
    have h0 := norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp (le_antisymm hsq (sq_nonneg _)))
    rw [toLpLin_apply, WithLp.ofLp_toLp] at h0
    exact congrArg WithLp.ofLp h0
  -- Then `v` is an eigenvector of `A + HC` for the eigenvalue `z`.
  obtain ⟨H, hH⟩ := LinearSystem.detectable_iff.mp hD.complexify
  refine schurStable_iff_det.mp hH z hz (exists_mulVec_eq_zero_iff.mp ⟨v, hv0, ?_⟩)
  rw [sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, hCv, mulVec_zero,
    add_zero, ← hv, sub_self]

/-- Part of Lemma 3.2.2, from the bounded real lemma: a stabilizable and detectable system with
`‖G(z₀)‖ < ‖G‖_H∞ < ∞` for some `|z₀| = 1` has `A` Schur stable. -/
theorem BoundedRealLemma.schurStable (hBRL : BoundedRealLemma) (S : LinearSystem 𝕜 m n p)
    (hS : S.Stabilizable) (hD : S.Detectable)
    (hz₀ : ∃ z₀ : ℂ, ‖z₀‖ = 1 ∧
      ‖S.complexify.transferFunction z₀‖ < (hInfNorm S.complexify.transferFunction).toReal) :
    SchurStable S.A := by
  obtain ⟨z₀, -, hz₀G⟩ := hz₀
  exact hBRL.schurStable_of_ne_top S hS hD
    (ENNReal.toReal_pos_iff.mp ((norm_nonneg _).trans_lt hz₀G)).2.ne

/-- The certificate for `K = 0` and `r := ‖G‖_H∞⁻¹`, under the hypotheses of Corollary 4.2.2. -/
theorem BoundedRealLemma.certificate_zero (hBRL : BoundedRealLemma) (S : LinearSystem 𝕜 m n p)
    (hS : S.Stabilizable) (hD : S.Detectable)
    (hz₀ : ∃ z₀ : ℂ, ‖z₀‖ = 1 ∧
      ‖S.complexify.transferFunction z₀‖ < (hInfNorm S.complexify.transferFunction).toReal) :
    S.Certificate 0 (1 / (hInfNorm S.complexify.transferFunction).toReal) := by
  have hA := hBRL.schurStable S hS hD hz₀
  obtain ⟨z₀, hz₀1, hz₀G⟩ := hz₀
  have hg : 0 < (hInfNorm S.complexify.transferFunction).toReal := (norm_nonneg _).trans_lt hz₀G
  have hG : hInfNorm S.complexify.transferFunction ≠ ⊤ := (ENNReal.toReal_pos_iff.mp hg).2.ne
  obtain ⟨P, hP, hker, hdiss⟩ := hBRL.exists_storage_of_le S hS hD (one_div_pos.mpr hg)
    (by rw [one_div_one_div, ENNReal.ofReal_toReal hG]) ⟨z₀, hz₀1, by rwa [one_div_one_div]⟩
  refine ⟨?_, by rwa [S.loopShift_zero], P, hP, hker, fun u x y h t ↦ ?_⟩
  · rw [mem_admissibleFeedback, Matrix.mul_zero, sub_zero, det_one]
    exact one_ne_zero
  · obtain ⟨hx, hy⟩ := LinearSystem.mem_behaviour.mp h t
    rw [map_zero, LinearMap.zero_apply, sub_zero, hx, hy]
    exact hdiss (x t) (u t)

/-- If `p = 0`, the hypothesis `‖G(z₀)‖ < ‖G‖_H∞` fails, as every `0 × m` matrix is zero. -/
theorem ne_zero_of_lt_hInfNorm {S : LinearSystem 𝕜 m n p}
    (hz₀ : ∃ z₀ : ℂ, ‖z₀‖ = 1 ∧
      ‖S.complexify.transferFunction z₀‖ < (hInfNorm S.complexify.transferFunction).toReal) :
    p ≠ 0 := by
  rintro rfl
  obtain ⟨z₀, -, hz₀G⟩ := hz₀
  have hH : hInfNorm S.complexify.transferFunction = 0 :=
    le_antisymm (iSup₂_le fun z _ ↦ by
      rw [Subsingleton.elim (S.complexify.transferFunction z) 0, eNorm_zero]) zero_le
  rw [hH, ENNReal.toReal_zero, Subsingleton.elim (S.complexify.transferFunction z₀) 0,
    norm_zero] at hz₀G
  exact lt_irrefl 0 hz₀G

/-- Corollary 4.2.2 (c), and the case `‖D‖ = ‖G‖_H∞` of (a) and (b) (Finding F16): if
`‖G‖_H∞ γ < 1` for some `γ` with `‖f(ξ)‖ ≤ γ‖ξ‖` for all `ξ`, then `(A, B, C, D, f)` is
globally exponentially stable. -/
theorem BoundedRealLemma.isGloballyExponentiallyStable_of_smallGain (hBRL : BoundedRealLemma)
    {S : LinearSystem 𝕜 m n p} (hS : S.Stabilizable) (hD : S.Detectable)
    (hz₀ : ∃ z₀ : ℂ, ‖z₀‖ = 1 ∧
      ‖S.complexify.transferFunction z₀‖ < (hInfNorm S.complexify.transferFunction).toReal)
    {f : EuclideanSpace 𝕜 (Fin p) → EuclideanSpace 𝕜 (Fin m)}
    (hf : ∃ γ : ℝ, (hInfNorm S.complexify.transferFunction).toReal * γ < 1 ∧
      ∀ ξ, ‖f ξ‖ ≤ γ * ‖ξ‖) :
    S.IsGloballyExponentiallyStable f := by
  have hcert := hBRL.certificate_zero S hS hD hz₀
  obtain ⟨z₀, -, hz₀G⟩ := hz₀
  obtain ⟨γ, hgγ, hγ⟩ := hf
  have hg : 0 < (hInfNorm S.complexify.transferFunction).toReal := (norm_nonneg _).trans_lt hz₀G
  -- Replace `γ` by `max γ 0`, which is below `‖G‖_H∞⁻¹`.
  have hγ' : ∀ ξ, ‖f ξ‖ ≤ max γ 0 * ‖ξ‖ := fun ξ ↦
    (hγ ξ).trans (mul_le_mul_of_nonneg_right (le_max_left γ 0) (norm_nonneg ξ))
  have hlt : max γ 0 < 1 / (hInfNorm S.complexify.transferFunction).toReal := by
    rw [lt_div_iff₀ hg, mul_comm]
    rcases le_total 0 γ with h0 | h0
    · rwa [max_eq_left h0]
    · rw [max_eq_right h0, mul_zero]
      exact one_pos
  refine proposition421c S 0 _ f (one_div_pos.mpr hg) hD hcert
    ⟨1 / (hInfNorm S.complexify.transferFunction).toReal - max γ 0, sub_pos.mpr hlt,
      fun ξ ↦ ?_⟩
  rw [sub_sub_cancel, map_zero, LinearMap.zero_apply, sub_zero]
  exact hγ' ξ

/-- Corollary 4.2.2 (a): if `‖G‖_H∞ ‖f(ξ)‖ ≤ ‖ξ‖` for all `ξ` and `‖D‖ γ < 1` for some `γ` with
`‖f(ξ)‖ ≤ γ‖ξ‖` for all `ξ`, then `(A, B, C, D, f)` is globally stable. -/
theorem BoundedRealLemma.isGloballyStable_of_smallGain (hBRL : BoundedRealLemma)
    {S : LinearSystem 𝕜 m n p} (hS : S.Stabilizable) (hD : S.Detectable)
    (hz₀ : ∃ z₀ : ℂ, ‖z₀‖ = 1 ∧
      ‖S.complexify.transferFunction z₀‖ < (hInfNorm S.complexify.transferFunction).toReal)
    {f : EuclideanSpace 𝕜 (Fin p) → EuclideanSpace 𝕜 (Fin m)}
    (hf : ∀ ξ, (hInfNorm S.complexify.transferFunction).toReal * ‖f ξ‖ ≤ ‖ξ‖)
    (hDf : ∃ γ : ℝ, ‖S.D‖ * γ < 1 ∧ ∀ ξ, ‖f ξ‖ ≤ γ * ‖ξ‖) :
    S.IsGloballyStable f := by
  have hg : 0 < (hInfNorm S.complexify.transferFunction).toReal := by
    obtain ⟨z₀, -, hz₀G⟩ := hz₀
    exact (norm_nonneg _).trans_lt hz₀G
  rcases lt_or_ge ‖S.D‖ (hInfNorm S.complexify.transferFunction).toReal with hDg | hDg
  · refine proposition421a S 0 _ f (one_div_pos.mpr hg) (hBRL.certificate_zero S hS hD hz₀)
      (by rwa [S.loopShift_zero, one_div_one_div]) fun ξ ↦ ?_
    rw [map_zero, LinearMap.zero_apply, sub_zero, one_div, inv_mul_eq_div, le_div_iff₀ hg,
      mul_comm]
    exact hf ξ
  · obtain ⟨γ, hDγ, hγ⟩ := hDf
    refine (hBRL.isGloballyExponentiallyStable_of_smallGain hS hD hz₀ ⟨γ, ?_, hγ⟩).1
    rcases le_total 0 γ with h0 | h0
    · exact (mul_le_mul_of_nonneg_right hDg h0).trans_lt hDγ
    · nlinarith

/-- Corollary 4.2.2 (b): if `f` is continuous, `‖G‖_H∞ ‖f(ξ)‖ < ‖ξ‖` for all `ξ ≠ 0`, and
`‖D‖ γ < 1` for some `γ` with `‖f(ξ)‖ ≤ γ‖ξ‖` for all `ξ`, then `(A, B, C, D, f)` is globally
asymptotically stable. -/
theorem BoundedRealLemma.isGloballyAsymptoticallyStable_of_smallGain (hBRL : BoundedRealLemma)
    {S : LinearSystem 𝕜 m n p} (hS : S.Stabilizable) (hD : S.Detectable)
    (hz₀ : ∃ z₀ : ℂ, ‖z₀‖ = 1 ∧
      ‖S.complexify.transferFunction z₀‖ < (hInfNorm S.complexify.transferFunction).toReal)
    {f : EuclideanSpace 𝕜 (Fin p) → EuclideanSpace 𝕜 (Fin m)} (hfc : Continuous f)
    (hf : ∀ ξ, ξ ≠ 0 → (hInfNorm S.complexify.transferFunction).toReal * ‖f ξ‖ < ‖ξ‖)
    (hDf : ∃ γ : ℝ, ‖S.D‖ * γ < 1 ∧ ∀ ξ, ‖f ξ‖ ≤ γ * ‖ξ‖) :
    S.IsGloballyAsymptoticallyStable f := by
  have hg : 0 < (hInfNorm S.complexify.transferFunction).toReal := by
    obtain ⟨z₀, -, hz₀G⟩ := hz₀
    exact (norm_nonneg _).trans_lt hz₀G
  rcases lt_or_ge ‖S.D‖ (hInfNorm S.complexify.transferFunction).toReal with hDg | hDg
  · refine proposition421b S 0 _ f (ne_zero_of_lt_hInfNorm hz₀) (one_div_pos.mpr hg)
      (hBRL.certificate_zero S hS hD hz₀) hfc (by rwa [S.loopShift_zero, one_div_one_div])
      fun ξ hξ ↦ ?_
    rw [map_zero, LinearMap.zero_apply, sub_zero, one_div, inv_mul_eq_div, lt_div_iff₀ hg,
      mul_comm]
    exact hf ξ hξ
  · obtain ⟨γ, hDγ, hγ⟩ := hDf
    refine (hBRL.isGloballyExponentiallyStable_of_smallGain hS hD hz₀
      ⟨γ, ?_, hγ⟩).isGloballyAsymptoticallyStable
    rcases le_total 0 γ with h0 | h0
    · exact (mul_le_mul_of_nonneg_right hDg h0).trans_lt hDγ
    · nlinarith

/-- Corollary 5.3.2: if some `α ∈ K∞` gives `‖G‖_H∞ ‖f(ξ)‖ ≤ ‖ξ‖ − α(‖ξ‖)` for all `ξ`, then
`(A, B, C, D, f)` is ISS. -/
theorem BoundedRealLemma.isISS_of_smallGain (hBRL : BoundedRealLemma)
    {S : LinearSystem 𝕜 m n p} (hS : S.Stabilizable) (hD : S.Detectable)
    (hz₀ : ∃ z₀ : ℂ, ‖z₀‖ = 1 ∧
      ‖S.complexify.transferFunction z₀‖ < (hInfNorm S.complexify.transferFunction).toReal)
    {f : EuclideanSpace 𝕜 (Fin p) → EuclideanSpace 𝕜 (Fin m)}
    (hf : ∃ α : ℝ≥0 → ℝ≥0, IsClassKInf α ∧
      ∀ ξ, (hInfNorm S.complexify.transferFunction).toReal * ‖f ξ‖ ≤ ‖ξ‖ - α ‖ξ‖₊) :
    S.IsISS f := by
  have hg : 0 < (hInfNorm S.complexify.transferFunction).toReal := by
    obtain ⟨z₀, -, hz₀G⟩ := hz₀
    exact (norm_nonneg _).trans_lt hz₀G
  obtain ⟨α, hα, hfα⟩ := hf
  have hc : 0 < (1 / (hInfNorm S.complexify.transferFunction).toReal).toNNReal :=
    Real.toNNReal_pos.mpr (one_div_pos.mpr hg)
  refine theorem531 S 0 _ f (one_div_pos.mpr hg) hD (hBRL.certificate_zero S hS hD hz₀)
    ⟨(fun s ↦ (1 / (hInfNorm S.complexify.transferFunction).toReal).toNNReal * s) ∘ α,
      (isClassKInf_const_mul hc).comp hα, fun ξ ↦ ?_⟩
  have h1 : (((fun s ↦ (1 / (hInfNorm S.complexify.transferFunction).toReal).toNNReal * s) ∘ α)
      ‖ξ‖₊ : ℝ) = 1 / (hInfNorm S.complexify.transferFunction).toReal * α ‖ξ‖₊ := by
    rw [Function.comp_apply, NNReal.coe_mul, Real.coe_toNNReal _ (one_div_pos.mpr hg).le]
  rw [h1, map_zero, LinearMap.zero_apply, sub_zero, ← mul_sub, one_div, inv_mul_eq_div,
    le_div_iff₀ hg, mul_comm]
  exact hfα ξ

/-- `‖D^K‖ < 1/r` and `‖G^K(z₀)‖ < 1/r`, from `B_C(K, r) ⊆ S_C(G)` and
`‖G^K(z₀)‖ < ‖G^K‖_H∞` for some `|z₀| = 1`, by Lemma 4.2.4 (Finding F17). -/
theorem norm_loopShift_D_lt_of_lt_hInfNorm (S : LinearSystem 𝕜 m n p)
    (K : Matrix (Fin m) (Fin p) 𝕜) {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball (K.map (toComplex 𝕜)) r ⊆ S.stabilizingFeedback)
    (hz₀ : ∃ z₀ : ℂ, ‖z₀‖ = 1 ∧
      ‖(S.complexify.loopShift (K.map (toComplex 𝕜))).transferFunction z₀‖ <
        (hInfNorm (S.complexify.loopShift (K.map (toComplex 𝕜))).transferFunction).toReal) :
    ‖(S.loopShift K).D‖ < 1 / r ∧ ∃ z₀ : ℂ, ‖z₀‖ = 1 ∧
      ‖(S.complexify.loopShift (K.map (toComplex 𝕜))).transferFunction z₀‖ < 1 / r := by
  obtain ⟨z₀, hz₀1, hz₀G⟩ := hz₀
  obtain ⟨hKc, hG⟩ := (S.ball_subset_stabilizingFeedback_iff_hInfNorm_le _ hr).mp hball
  obtain ⟨-, hKstab⟩ := LinearSystem.mem_stabilizingFeedback.mp hKc
  have hle := ENNReal.toReal_le_of_le_ofReal (one_div_pos.mpr hr).le hG
  refine ⟨(norm_loopShift_D_lt_iff S K hr hball).mpr ?_, z₀, hz₀1, hz₀G.trans_le hle⟩
  by_contra h
  push Not at h
  -- Then `‖G^K‖ ≡ 1/r` on `|z| ≥ 1`, so `‖G^K(z₀)‖ = 1/r ≥ ‖G^K‖_H∞`.
  have heq := (S.complexify.loopShift (K.map (toComplex 𝕜))).norm_transferFunction_eq_of_norm_eq_one
    hKstab h hz₀1
  linarith

/-- Corollary 4.2.5 (a), for any number of inputs and outputs (Finding F17): if
`‖f(ξ) − Kξ‖ ≤ r‖ξ‖` for all `ξ`, then `(A, B, C, D, f)` is globally stable. -/
theorem BoundedRealLemma.isGloballyStable_of_lt_hInfNorm (hBRL : BoundedRealLemma)
    {S : LinearSystem 𝕜 m n p} (hS : S.Stabilizable) (hD : S.Detectable)
    {K : Matrix (Fin m) (Fin p) 𝕜} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball (K.map (toComplex 𝕜)) r ⊆ S.stabilizingFeedback)
    (hz₀ : ∃ z₀ : ℂ, ‖z₀‖ = 1 ∧
      ‖(S.complexify.loopShift (K.map (toComplex 𝕜))).transferFunction z₀‖ <
        (hInfNorm (S.complexify.loopShift (K.map (toComplex 𝕜))).transferFunction).toReal)
    {f : EuclideanSpace 𝕜 (Fin p) → EuclideanSpace 𝕜 (Fin m)}
    (hf : ∀ ξ, ‖f ξ - toEuclideanLin K ξ‖ ≤ r * ‖ξ‖) :
    S.IsGloballyStable f := by
  obtain ⟨hDK, hz₀'⟩ := norm_loopShift_D_lt_of_lt_hInfNorm S K hr hball hz₀
  exact hBRL.isGloballyStable hS hD hr hball hz₀' hDK hf

/-- Corollary 4.2.5 (b), for any number of inputs and outputs (Finding F17): if `p ≥ 1`, `f` is
continuous and `‖f(ξ) − Kξ‖ < r‖ξ‖` for all `ξ ≠ 0`, then `(A, B, C, D, f)` is globally
asymptotically stable. -/
theorem BoundedRealLemma.isGloballyAsymptoticallyStable_of_lt_hInfNorm
    (hBRL : BoundedRealLemma) {S : LinearSystem 𝕜 m n p} (hp : p ≠ 0) (hS : S.Stabilizable)
    (hD : S.Detectable) {K : Matrix (Fin m) (Fin p) 𝕜} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball (K.map (toComplex 𝕜)) r ⊆ S.stabilizingFeedback)
    (hz₀ : ∃ z₀ : ℂ, ‖z₀‖ = 1 ∧
      ‖(S.complexify.loopShift (K.map (toComplex 𝕜))).transferFunction z₀‖ <
        (hInfNorm (S.complexify.loopShift (K.map (toComplex 𝕜))).transferFunction).toReal)
    {f : EuclideanSpace 𝕜 (Fin p) → EuclideanSpace 𝕜 (Fin m)} (hfc : Continuous f)
    (hf : ∀ ξ, ξ ≠ 0 → ‖f ξ - toEuclideanLin K ξ‖ < r * ‖ξ‖) :
    S.IsGloballyAsymptoticallyStable f := by
  obtain ⟨hDK, hz₀'⟩ := norm_loopShift_D_lt_of_lt_hInfNorm S K hr hball hz₀
  exact hBRL.isGloballyAsymptoticallyStable hp hS hD hr hball hz₀' hfc hDK hf

/-- Corollary 4.2.5 (c), for any number of inputs and outputs (Finding F17): if some `δ > 0`
gives `‖f(ξ) − Kξ‖ ≤ (r − δ)‖ξ‖` for all `ξ`, then `(A, B, C, D, f)` is globally exponentially
stable. -/
theorem BoundedRealLemma.isGloballyExponentiallyStable_of_lt_hInfNorm
    (hBRL : BoundedRealLemma) {S : LinearSystem 𝕜 m n p} (hS : S.Stabilizable)
    (hD : S.Detectable) {K : Matrix (Fin m) (Fin p) 𝕜} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball (K.map (toComplex 𝕜)) r ⊆ S.stabilizingFeedback)
    (hz₀ : ∃ z₀ : ℂ, ‖z₀‖ = 1 ∧
      ‖(S.complexify.loopShift (K.map (toComplex 𝕜))).transferFunction z₀‖ <
        (hInfNorm (S.complexify.loopShift (K.map (toComplex 𝕜))).transferFunction).toReal)
    {f : EuclideanSpace 𝕜 (Fin p) → EuclideanSpace 𝕜 (Fin m)}
    (hf : ∃ δ : ℝ, 0 < δ ∧ ∀ ξ, ‖f ξ - toEuclideanLin K ξ‖ ≤ (r - δ) * ‖ξ‖) :
    S.IsGloballyExponentiallyStable f :=
  hBRL.isGloballyExponentiallyStable hS hD hr hball
    (norm_loopShift_D_lt_of_lt_hInfNorm S K hr hball hz₀).2 hf

end LureStability
