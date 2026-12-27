module

public import LureStability.BoundedReal

/-!
# Bounded transfer functions and Schur stability

* `LinearSystem.exists_norm_transferFunction_le_of_schurStable`: if `A` is Schur stable, then `G`
  is bounded on `|z| ≥ 1`.
* `LinearSystem.schurStable_of_hInfNorm_ne_top`: the converse for stabilizable and detectable
  systems, which is the direction of Lemma 3.2.2 that the thesis uses. The thesis cites it from
  [42, Theorem 2]. The proof here does not use the bounded real lemma, so the proof of that lemma
  can use it.

For the converse, let `A + BF` and `A + HC` be Schur stable and `‖G(z)‖ ≤ c` for `|z| > 1`. Then
the solution `ξ` of `zξ = Aξ + v` satisfies `‖ξ‖ ≤ M‖v‖`, with `M` independent of `z` and `v`
(`LinearSystem.exists_norm_le_mul_norm_of_smul_eq`):

* The solution `x` of `zx = (A + BF)x + v` is bounded by a multiple of `‖v‖`.
* `e := ξ − x` solves `ze = Ae + Bu` with `u := −Fx`, so `Ce = G(z)u − Du` is bounded too.
* `ze = (A + HC)e + (Bu − HCe)`, so `e` is bounded.

Now suppose that `A` has an eigenvalue of modulus at least `1`, and let `μ` be one of largest
modulus, with eigenvector `w`. For `t > 0`, `z := (1 + t)μ` is not an eigenvalue, and
`ξ := (tμ)⁻¹w` solves `zξ = Aξ + w`. So `1 ≤ Mt|μ|` for every `t > 0`, which is false.
-/

@[expose] public section

open Filter Matrix Topology
open scoped ENNReal Matrix.Norms.L2Operator

namespace LureStability

variable {𝕜 : Type*} [RCLike 𝕜] {m n p : ℕ}

namespace LinearSystem

/-- A Schur stable system has a bounded transfer function on `|z| ≥ 1`: `G` is continuous there,
and `G(z) → D` as `|z| → ∞`. -/
theorem exists_norm_transferFunction_le_of_schurStable (T : LinearSystem ℂ m n p)
    (hA : SchurStable T.A) : ∃ c, ∀ z : ℂ, 1 ≤ ‖z‖ → ‖T.transferFunction z‖ ≤ c := by
  have hcont : ContinuousOn T.transferFunction {z : ℂ | 1 ≤ ‖z‖} := fun z hz ↦
    (T.continuousAt_transferFunction (isUnit_iff_ne_zero.mpr
      (schurStable_iff_det.mp hA z hz))).continuousWithinAt
  -- Outside a bounded set, `‖G(z)‖ < ‖D‖ + 1`; the rest of `|z| ≥ 1` is compact.
  have hev : ∀ᶠ z in Bornology.cobounded ℂ, ‖T.transferFunction z‖ < ‖T.D‖ + 1 :=
    T.tendsto_transferFunction_cobounded.norm.eventually (gt_mem_nhds (lt_add_one _))
  have hFc : IsClosed ({z : ℂ | 1 ≤ ‖z‖} ∩
      (fun z ↦ ‖T.transferFunction z‖) ⁻¹' Set.Ici (‖T.D‖ + 1)) :=
    hcont.norm.preimage_isClosed_of_isClosed (isClosed_le continuous_const continuous_norm)
      isClosed_Ici
  have hFb : Bornology.IsBounded ({z : ℂ | 1 ≤ ‖z‖} ∩
      (fun z ↦ ‖T.transferFunction z‖) ⁻¹' Set.Ici (‖T.D‖ + 1)) := by
    refine (Bornology.isBounded_compl_iff.mpr (Bornology.isCobounded_def.mpr hev)).subset ?_
    intro z hz
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
    exact hz.2
  obtain ⟨c, hc⟩ := (Metric.isCompact_of_isClosed_isBounded hFc hFb).exists_bound_of_continuousOn
    (hcont.mono Set.inter_subset_left)
  refine ⟨max c (‖T.D‖ + 1), fun z hz ↦ ?_⟩
  by_cases hzD : ‖T.D‖ + 1 ≤ ‖T.transferFunction z‖
  · exact (hc z ⟨hz, hzD⟩).trans (le_max_left _ _)
  · exact (not_le.mp hzD).le.trans (le_max_right _ _)

end LinearSystem

/-- If `A` is Schur stable, then `(zI − A)⁻¹` is bounded on `|z| ≥ 1`. -/
theorem exists_norm_inv_smul_one_sub_le {A : Matrix (Fin n) (Fin n) ℂ} (hA : SchurStable A) :
    ∃ c, ∀ z : ℂ, 1 ≤ ‖z‖ → ‖(z • 1 - A)⁻¹‖ ≤ c := by
  obtain ⟨c, hc⟩ :=
    (⟨A, 1, 1, 0⟩ : LinearSystem ℂ n n n).exists_norm_transferFunction_le_of_schurStable hA
  exact ⟨c, fun z hz ↦ by simpa [LinearSystem.transferFunction] using hc z hz⟩

/-- If `zI − A` is invertible and `zξ = Aξ + v`, then `ξ = (zI − A)⁻¹v`. -/
theorem eq_inv_apply_of_smul_eq {A : Matrix (Fin n) (Fin n) ℂ} {z : ℂ}
    (hz : IsUnit (z • 1 - A).det) {ξ v : EuclideanSpace ℂ (Fin n)}
    (h : z • ξ = toEuclideanLin A ξ + v) : ξ = toEuclideanLin (z • 1 - A)⁻¹ v := by
  have hv : toEuclideanLin (z • 1 - A) ξ = v := by
    rw [map_sub, map_smul, toLpLin_one, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, h, add_sub_cancel_left]
  rw [← hv, ← LinearMap.comp_apply, ← toLpLin_mul_same, nonsing_inv_mul _ hz, toLpLin_one,
    LinearMap.id_apply]

namespace LinearSystem

/-- For a stabilizable and detectable system with `‖G(z)‖ ≤ c` on `|z| > 1`, the solutions of
`zξ = Aξ + v` satisfy `‖ξ‖ ≤ M‖v‖`, with `M` independent of `z` and `v`. -/
theorem exists_norm_le_mul_norm_of_smul_eq (S : LinearSystem ℂ m n p) (hS : S.Stabilizable)
    (hD : S.Detectable) {c : ℝ} (hc : ∀ z : ℂ, 1 < ‖z‖ → ‖S.transferFunction z‖ ≤ c) :
    ∃ M, ∀ z : ℂ, 1 < ‖z‖ → IsUnit (z • 1 - S.A).det → ∀ ξ v : EuclideanSpace ℂ (Fin n),
      z • ξ = toEuclideanLin S.A ξ + v → ‖ξ‖ ≤ M * ‖v‖ := by
  obtain ⟨F, hF⟩ := hS
  obtain ⟨H, hH⟩ := detectable_iff.mp hD
  obtain ⟨a, ha⟩ := exists_norm_inv_smul_one_sub_le hF
  obtain ⟨b, hb⟩ := exists_norm_inv_smul_one_sub_le hH
  refine ⟨a + b * (‖S.B‖ * (‖F‖ * a) + ‖H‖ * ((c + ‖S.D‖) * (‖F‖ * a))),
    fun z hz hdet ξ v hξ ↦ ?_⟩
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb z hz.le)
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc z hz)
  -- The solution `x` for `A + BF`.
  obtain ⟨x, hx⟩ : ∃ x, x = toEuclideanLin (z • 1 - (S.A + S.B * F))⁻¹ v := ⟨_, rfl⟩
  have hxn : ‖x‖ ≤ a * ‖v‖ := by
    rw [hx]
    exact (norm_toEuclideanLin_apply_le _ v).trans
      (mul_le_mul_of_nonneg_right (ha z hz.le) (norm_nonneg v))
  have hxz : z • x = toEuclideanLin S.A x + toEuclideanLin S.B (toEuclideanLin F x) + v := by
    have h := smul_inv_apply_eq (isUnit_iff_ne_zero.mpr (schurStable_iff_det.mp hF z hz.le)) v
    rw [← hx, map_add, LinearMap.add_apply, toLpLin_mul_same, LinearMap.comp_apply] at h
    exact h
  -- `e := ξ − x` solves `ze = Ae + Bu` with `u := −Fx`.
  obtain ⟨u, hu⟩ : ∃ u, u = -toEuclideanLin F x := ⟨_, rfl⟩
  have hun : ‖u‖ ≤ ‖F‖ * a * ‖v‖ := by
    rw [hu, norm_neg, mul_assoc]
    exact (norm_toEuclideanLin_apply_le F x).trans (mul_le_mul_of_nonneg_left hxn (norm_nonneg F))
  obtain ⟨e, he⟩ : ∃ e, e = ξ - x := ⟨_, rfl⟩
  have hez : z • e = toEuclideanLin S.A e + toEuclideanLin S.B u := by
    rw [he, hu, smul_sub, hξ, hxz, map_sub, map_neg]
    abel
  -- `Ce = G(z)u − Du`.
  have hCe : ‖toEuclideanLin S.C e‖ ≤ (c + ‖S.D‖) * ‖u‖ := by
    have h : toEuclideanLin S.C e =
        toEuclideanLin (S.transferFunction z) u - toEuclideanLin S.D u := by
      rw [S.transferFunction_apply hdet hez, add_sub_cancel_right]
    rw [h, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_toEuclideanLin_apply_le _ u).trans
        (mul_le_mul_of_nonneg_right (hc z hz) (norm_nonneg u)))
      (norm_toEuclideanLin_apply_le _ u))
  -- `ze = (A + HC)e + (Bu − HCe)`.
  have hen : ‖e‖ ≤ b * (‖S.B‖ * ‖u‖ + ‖H‖ * ((c + ‖S.D‖) * ‖u‖)) := by
    have h : z • e = toEuclideanLin (S.A + H * S.C) e +
        (toEuclideanLin S.B u - toEuclideanLin H (toEuclideanLin S.C e)) := by
      rw [hez, map_add, LinearMap.add_apply, toLpLin_mul_same, LinearMap.comp_apply]
      abel
    rw [eq_inv_apply_of_smul_eq
      (isUnit_iff_ne_zero.mpr (schurStable_iff_det.mp hH z hz.le)) h]
    refine (norm_toEuclideanLin_apply_le _ _).trans
      (mul_le_mul (hb z hz.le) ?_ (norm_nonneg _) hb0)
    exact (norm_sub_le _ _).trans (add_le_add (norm_toEuclideanLin_apply_le _ u)
      ((norm_toEuclideanLin_apply_le _ _).trans
        (mul_le_mul_of_nonneg_left hCe (norm_nonneg H))))
  have hK : 0 ≤ b * (‖S.B‖ + ‖H‖ * (c + ‖S.D‖)) := by positivity
  calc ‖ξ‖ = ‖x + e‖ := by rw [he, add_sub_cancel]
    _ ≤ ‖x‖ + ‖e‖ := norm_add_le _ _
    _ ≤ a * ‖v‖ + b * (‖S.B‖ + ‖H‖ * (c + ‖S.D‖)) * ‖u‖ :=
        add_le_add hxn (hen.trans (le_of_eq (by ring)))
    _ ≤ a * ‖v‖ + b * (‖S.B‖ + ‖H‖ * (c + ‖S.D‖)) * (‖F‖ * a * ‖v‖) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hun hK)
    _ = (a + b * (‖S.B‖ * (‖F‖ * a) + ‖H‖ * ((c + ‖S.D‖) * (‖F‖ * a)))) * ‖v‖ := by ring

/-- Lemma 3.2.2 over `ℂ`, for a transfer function with `‖G(z)‖ ≤ c` on `|z| > 1`. -/
theorem schurStable_of_norm_transferFunction_le (S : LinearSystem ℂ m n p) (hS : S.Stabilizable)
    (hD : S.Detectable) {c : ℝ} (hc : ∀ z : ℂ, 1 < ‖z‖ → ‖S.transferFunction z‖ ≤ c) :
    SchurStable S.A := by
  obtain ⟨M, hM⟩ := S.exists_norm_le_mul_norm_of_smul_eq hS hD hc
  refine schurStable_iff_det.mpr fun z₁ hz₁ hdet₁ ↦ ?_
  -- `μ` is an eigenvalue of largest modulus, and `w` an eigenvector.
  obtain ⟨μ, hμ, hmax⟩ := Set.exists_max_image (spectrum ℂ S.A) (fun z ↦ ‖z‖)
    S.A.finite_spectrum ⟨z₁, mem_spectrum_iff_det.mpr hdet₁⟩
  have hμ1 : 1 ≤ ‖μ‖ := hz₁.trans (hmax z₁ (mem_spectrum_iff_det.mpr hdet₁))
  have hμ0 : 0 < ‖μ‖ := one_pos.trans_le hμ1
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.mpr (mem_spectrum_iff_det.mp hμ)
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hv
  obtain ⟨w, hw⟩ : ∃ w : EuclideanSpace ℂ (Fin n), w = WithLp.toLp 2 v := ⟨_, rfl⟩
  have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr fun h ↦ hv0 (congrArg WithLp.ofLp (hw ▸ h))
  have hAw : toEuclideanLin S.A w = μ • w := by
    rw [hw, toLpLin_apply, WithLp.ofLp_toLp, ← hv, WithLp.toLp_smul]
  -- Take `t` with `Mt|μ| < 1`.
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 / ((|M| + 1) * ‖μ‖) := ⟨_, rfl⟩
  have hM1 : 0 < |M| + 1 := by positivity
  have ht0 : 0 < t := by rw [ht]; positivity
  have htM : (|M| + 1) * (t * ‖μ‖) = 1 := by
    rw [ht]
    field_simp
  have hμc : μ ≠ 0 := norm_pos_iff.mp hμ0
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have hzn : ‖((1 + t : ℝ) : ℂ) * μ‖ = (1 + t) * ‖μ‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hzμ : ‖μ‖ < ‖((1 + t : ℝ) : ℂ) * μ‖ := by
    rw [hzn]
    nlinarith
  have hdet : IsUnit ((((1 + t : ℝ) : ℂ) * μ) • 1 - S.A).det :=
    isUnit_iff_ne_zero.mpr fun h ↦ (hmax _ (mem_spectrum_iff_det.mpr h)).not_gt hzμ
  have hξ : (((1 + t : ℝ) : ℂ) * μ) • ((t : ℂ) * μ)⁻¹ • w =
      toEuclideanLin S.A (((t : ℂ) * μ)⁻¹ • w) + w := by
    rw [map_smul, hAw, smul_smul, smul_smul]
    nth_rewrite 3 [← one_smul ℂ w]
    rw [← add_smul]
    congr 1
    push_cast
    field_simp
  have h := hM _ (hμ1.trans_lt hzμ) hdet _ _ hξ
  rw [norm_smul, norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le] at h
  have h1 := le_of_mul_le_mul_right h hw0
  have h2 : 0 < t * ‖μ‖ := mul_pos ht0 hμ0
  rw [inv_le_iff_one_le_mul₀ h2] at h1
  nlinarith [le_abs_self M]

/-- The direction of Lemma 3.2.2 that the thesis uses: a stabilizable and detectable system with
`‖G‖_H∞ < ∞` has a Schur stable `A`. -/
theorem schurStable_of_hInfNorm_ne_top (S : LinearSystem 𝕜 m n p) (hS : S.Stabilizable)
    (hD : S.Detectable) (hG : hInfNorm S.complexify.transferFunction ≠ ⊤) : SchurStable S.A := by
  refine schurStable_map_toComplex.mp ?_
  exact S.complexify.schurStable_of_norm_transferFunction_le hS.complexify hD.complexify
    ((hInfNorm_le_ofReal_iff ENNReal.toReal_nonneg).mp (ENNReal.ofReal_toReal hG).ge)

end LinearSystem

end LureStability
