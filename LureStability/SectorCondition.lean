module

public import LureStability.PositiveReal
public import LureStability.SmallGain

/-!
# Corollary 5.3.4: input-to-state stability under a sector condition

* Corollary 5.3.4 (p. 74), with the corrections from Finding F18:
  `BoundedRealLemma.isISS_of_sector`.

For a real SISO system and `k₁ < k₂`, put `k := ½(k₁ + k₂)` and `r := ½(k₂ − k₁)`. The sector
condition gives `|f(ξ) − kξ| ≤ r|ξ| − α(|ξ|)`, the hypothesis of Theorem 5.3.1 with `K = k`
(`norm_sub_le_of_sector`). Since `g^{k₁} = (1 − k₁g)⁻¹g`, away from finitely many points
`(1 − k₂g)/(1 − k₁g) = 1 − 2rg^{k₁}`, and both sides are positive real together
(`LinearSystem.isPositiveReal_loopShift_of_isPositiveReal`). Proposition 3.2.12 then gives
`B_C(k, r) ⊆ S_C(g)`, and Theorem 5.3.1 gives the corollary.

Lean's `S_C(g)` asks `A_k` to be Schur stable, and Proposition 3.2.12 (c) does not give this. The
thesis defines `S_C(g)` through `g^k ∈ H∞`, which for a stabilizable and detectable system is the
same by Lemma 3.2.2. The proof here supplies it in three steps:

1. At infinity `g^{k₁}` tends to `d^{k₁}`, so `1 − 2rd^{k₁} ≥ 0` and `1 − rd^{k₁} ≠ 0`, that is
   `k = k₁ + r ∈ A_C(d)` (`LinearSystem.neg_smul_one_mem_admissibleFeedback_of_isPositiveReal`).
2. Lemma 3.2.10 for the system shifted by `k`, with `ℓ := −r`, gives `‖g^k‖_H∞ ≤ 1/r`.
3. The bounded real lemma then makes `A_k` Schur stable (`BoundedRealLemma.schurStable_of_ne_top`).

Finding F18: as printed, (5.3.10) reads `k₁ξ² + ξα(|ξ|) ≤ f(ξ)ξ ≤ k₂ξ² − ξα(|ξ|)`. For `ξ < 0` the
terms `±ξα(|ξ|)` widen the sector instead of narrowing it, and the corollary fails; it holds with
`|ξ|α(|ξ|)`. At `ξ = 0` the condition says nothing about `f(0)`, while Theorem 5.3.1 needs
`f(0) = 0`, so the corollary assumes it.

The thesis's `k₁ ≠ d⁻¹` reads `k₁d ≠ 1`, which also covers `d = 0`. Positive realness of
`(1 − k₂g)/(1 − k₁g)` reads `(1 − k₁g(z))⁻¹(1 − k₂g(z))`. Lean's value of this at a zero of
`1 − k₁g` is `0`, and at an eigenvalue of `A` it is `(1 − k₁d)⁻¹(1 − k₂d)`, the limit at infinity,
so `IsPositiveReal` asks for no more than Definition 2.2.7 does.
-/

@[expose] public section

open Filter Matrix Topology
open scoped ComplexOrder ENNReal Matrix.Norms.L2Operator NNReal

namespace LureStability

namespace LinearSystem

variable {m n : ℕ}

/-- If `I + 2ℓG` is positive real, then `I + ℓD` is invertible, that is `−ℓI ∈ A_C(D)`. At
infinity `G` tends to `D`, so `(I + 2ℓD)* + (I + 2ℓD) ≥ 0`, and then `I + (I + 2ℓD) = 2(I + ℓD)` is
invertible by Lemma 2.2.10 for a single matrix. -/
theorem neg_smul_one_mem_admissibleFeedback_of_isPositiveReal (T : LinearSystem ℂ m n m)
    {ℓ : ℂ} (h : IsPositiveReal fun z ↦ 1 + (2 * ℓ) • T.transferFunction z) :
    (-ℓ) • (1 : Matrix (Fin m) (Fin m) ℂ) ∈ admissibleFeedback T.D := by
  have hlim : Tendsto (fun z ↦ 1 + (2 * ℓ) • T.transferFunction z) (Bornology.cobounded ℂ)
      (𝓝 (1 + (2 * ℓ) • T.D)) :=
    tendsto_const_nhds.add (T.tendsto_transferFunction_cobounded.const_smul (2 * ℓ))
  have hfar : ∀ᶠ z in Bornology.cobounded ℂ, 1 < ‖z‖ :=
    tendsto_norm_cobounded_atTop.eventually_gt_atTop 1
  have hD : ((1 + (2 * ℓ) • T.D)ᴴ + (1 + (2 * ℓ) • T.D)).PosSemidef :=
    isClosed_setOf_posSemidef_conjTranspose_add.mem_of_tendsto hlim (hfar.mono fun z hz ↦ h z hz)
  obtain ⟨hU, -⟩ := (posSemidef_conjTranspose_add_iff_cayley _).mp hD
  have h2 : (1 : Matrix (Fin m) (Fin m) ℂ) + (1 + (2 * ℓ) • T.D) = (2 : ℂ) • (1 + ℓ • T.D) := by
    rw [smul_add, smul_smul, two_smul]
    abel
  rw [h2, det_smul] at hU
  rw [mem_admissibleFeedback, Matrix.mul_smul, Matrix.mul_one, neg_smul, sub_neg_eq_add]
  exact (isUnit_of_mul_isUnit_right hU).ne_zero

/-- For `k₁I ∈ A_C(D)`: if `(I − k₁G)⁻¹(I − k₂G)` is positive real, then so is
`I + (k₁ − k₂)G^{k₁}`. Away from the eigenvalues of `A` and `A_{k₁}`, `G^{k₁} = (I − k₁G)⁻¹G`, so
the two agree. The second is the transfer function of
`(A_{k₁}, B_{k₁}, (k₁ − k₂)C_{k₁}, I + (k₁ − k₂)D_{k₁})`, so it extends to the remaining points. -/
theorem isPositiveReal_loopShift_of_isPositiveReal (T : LinearSystem ℂ m n m) {k₁ k₂ : ℂ}
    (hk₁ : k₁ • (1 : Matrix (Fin m) (Fin m) ℂ) ∈ admissibleFeedback T.D)
    (h : IsPositiveReal fun z ↦
      (1 - k₁ • T.transferFunction z)⁻¹ * (1 - k₂ • T.transferFunction z)) :
    IsPositiveReal fun z ↦ 1 + (k₁ - k₂) • (T.loopShift (k₁ • 1)).transferFunction z := by
  have hZ : (spectrum ℂ T.A ∪ spectrum ℂ (T.loopShift (k₁ • 1)).A).Finite :=
    (Matrix.finite_spectrum _).union (Matrix.finite_spectrum _)
  have hP : ∀ w : ℂ, 1 < ‖w‖ → w ∉ spectrum ℂ T.A ∪ spectrum ℂ (T.loopShift (k₁ • 1)).A →
      ((((T.loopShift (k₁ • 1)).mapOutput ((k₁ - k₂) • 1) 1).transferFunction w)ᴴ +
        ((T.loopShift (k₁ • 1)).mapOutput ((k₁ - k₂) • 1) 1).transferFunction w).PosSemidef := by
    intro w hw hwZ
    have hwA : IsUnit (w • 1 - T.A).det :=
      isUnit_iff_ne_zero.mpr fun h0 ↦ hwZ (Or.inl (mem_spectrum_iff_det.mpr h0))
    have hwK : IsUnit (w • 1 - (T.loopShift (k₁ • 1)).A).det :=
      isUnit_iff_ne_zero.mpr fun h0 ↦ hwZ (Or.inr (mem_spectrum_iff_det.mpr h0))
    obtain ⟨hdet, hGK⟩ := T.transferFunction_loopShift hk₁ hwA hwK
    rw [Matrix.mul_smul, Matrix.mul_one] at hdet
    -- `(I − k₁G)⁻¹(I − k₂G) = (I − k₁G)⁻¹((I − k₁G) + (k₁ − k₂)G) = I + (k₁ − k₂)G^{k₁}`.
    have key : (1 - k₁ • T.transferFunction w)⁻¹ * (1 - k₂ • T.transferFunction w) =
        1 + (k₁ - k₂) • (T.loopShift (k₁ • 1)).transferFunction w := by
      have h1 : 1 - k₂ • T.transferFunction w =
          (1 - k₁ • T.transferFunction w) + (k₁ - k₂) • T.transferFunction w := by
        rw [sub_smul]
        abel
      rw [hGK, feedbackShift, Matrix.mul_smul, Matrix.mul_one, h1, Matrix.mul_add,
        nonsing_inv_mul _ hdet, Matrix.mul_smul]
    rw [transferFunction_mapOutput, Matrix.smul_mul, Matrix.one_mul, ← key]
    exact h w hw
  intro z hz
  have := ((T.loopShift (k₁ • 1)).mapOutput ((k₁ - k₂) • 1) 1).transferFunction_of_finite
    (P := fun M ↦ (Mᴴ + M).PosSemidef) isClosed_setOf_posSemidef_conjTranspose_add hZ hP hz
  rwa [transferFunction_mapOutput, Matrix.smul_mul, Matrix.one_mul] at this

end LinearSystem

/-- The sector condition (5.3.10), corrected as in Finding F18, together with `f(0) = 0` gives the
hypothesis (5.3.2) of Theorem 5.3.1 with `K := ½(k₁ + k₂)` and `r := ½(k₂ − k₁)`:
`|f(ξ) − kξ| ≤ r|ξ| − α(|ξ|)`. -/
theorem norm_sub_le_of_sector {k₁ k₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)} (hf0 : f 0 = 0)
    {α : ℝ≥0 → ℝ≥0} (hα : IsClassK α)
    (hf : ∀ ξ : EuclideanSpace ℝ (Fin 1), k₁ * ξ 0 ^ 2 + |ξ 0| * α ‖ξ‖₊ ≤ f ξ 0 * ξ 0 ∧
      f ξ 0 * ξ 0 ≤ k₂ * ξ 0 ^ 2 - |ξ 0| * α ‖ξ‖₊)
    (ξ : EuclideanSpace ℝ (Fin 1)) :
    ‖f ξ - toEuclideanLin (((k₁ + k₂) / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ξ‖ ≤
      (k₂ - k₁) / 2 * ‖ξ‖ - α ‖ξ‖₊ := by
  have hn : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ = |v 0| := fun v ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs]
  rcases eq_or_ne (ξ 0) 0 with hs | hs
  · obtain rfl : ξ = 0 := norm_eq_zero.mp (by rw [hn, hs, abs_zero])
    simp [hf0, hα.map_zero]
  have hpos : 0 < |ξ 0| := abs_pos.mpr hs
  have hK : toEuclideanLin (((k₁ + k₂) / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ξ =
      ((k₁ + k₂) / 2) • ξ := by
    simp
  obtain ⟨hlo, hhi⟩ := hf ξ
  have h1 : k₁ * |ξ 0| ^ 2 = k₁ * ξ 0 ^ 2 := by rw [sq_abs]
  have h2 : k₂ * |ξ 0| ^ 2 = k₂ * ξ 0 ^ 2 := by rw [sq_abs]
  rw [hK, hn ξ, hn]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  -- Multiply by `|ξ|`: `|(f(ξ) − kξ)ξ| ≤ rξ² − |ξ|α(|ξ|)` is (5.3.10) minus `kξ²`.
  refine le_of_mul_le_mul_right ?_ hpos
  rw [← abs_mul, abs_le]
  constructor <;> linarith

/-- Corollary 5.3.4, with the corrections from Finding F18: let `(A, b, c, d)` be a real SISO
system that is stabilizable and detectable, with transfer function `g`. Let `k₁ < k₂` with
`k₁d ≠ 1`, let `(1 − k₂g)/(1 − k₁g)` be positive real, and for `k := ½(k₁ + k₂)` let
`|g^k(z₀)| < ‖g^k‖_H∞` for some `|z₀| = 1`. If `f(0) = 0` and some `α ∈ K∞` gives
`k₁ξ² + |ξ|α(|ξ|) ≤ f(ξ)ξ ≤ k₂ξ² − |ξ|α(|ξ|)` for all `ξ`, then `(A, b, c, d, f)` is ISS. Here
`ξ ∈ ℝ¹` has the single entry `ξ 0`, and `‖ξ‖ = |ξ 0|`. -/
theorem BoundedRealLemma.isISS_of_sector (hBRL : BoundedRealLemma) {n : ℕ}
    {S : LinearSystem ℝ 1 n 1} (hS : S.Stabilizable) (hD : S.Detectable) {k₁ k₂ : ℝ}
    (hk : k₁ < k₂) (hk₁ : k₁ * S.D 0 0 ≠ 1)
    (hPR : IsPositiveReal fun z ↦ (1 - (k₁ : ℂ) • S.complexify.transferFunction z)⁻¹ *
      (1 - (k₂ : ℂ) • S.complexify.transferFunction z))
    (hz₀ : ∃ z₀ : ℂ, ‖z₀‖ = 1 ∧
      ‖(S.complexify.loopShift ((((k₁ + k₂) / 2 : ℝ) : ℂ) • 1)).transferFunction z₀‖ <
        (hInfNorm
          (S.complexify.loopShift ((((k₁ + k₂) / 2 : ℝ) : ℂ) • 1)).transferFunction).toReal)
    {f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)} (hf0 : f 0 = 0)
    (hf : ∃ α : ℝ≥0 → ℝ≥0, IsClassKInf α ∧ ∀ ξ : EuclideanSpace ℝ (Fin 1),
      k₁ * ξ 0 ^ 2 + |ξ 0| * α ‖ξ‖₊ ≤ f ξ 0 * ξ 0 ∧
        f ξ 0 * ξ 0 ≤ k₂ * ξ 0 ^ 2 - |ξ 0| * α ‖ξ‖₊) :
    S.IsISS f := by
  have hr : 0 < (k₂ - k₁) / 2 := by linarith
  -- `k₁I ∈ A_C(d)`.
  have hK₁ : ((k₁ : ℂ) • 1 : Matrix (Fin 1) (Fin 1) ℂ) ∈ admissibleFeedback S.complexify.D := by
    rw [mem_admissibleFeedback, det_fin_one]
    have h : ((1 : Matrix (Fin 1) (Fin 1) ℂ) - S.complexify.D * ((k₁ : ℂ) • 1)) 0 0 =
        ((1 - k₁ * S.D 0 0 : ℝ) : ℂ) := by
      simp [LinearSystem.complexify_D, toComplex_real]
    rw [h, Complex.ofReal_ne_zero, sub_ne_zero]
    exact hk₁.symm
  -- `1 − 2rg^{k₁}` is positive real.
  have hPR₁ := S.complexify.isPositiveReal_loopShift_of_isPositiveReal hK₁ hPR
  have hℓ₁ : 2 * (-(((k₂ - k₁) / 2 : ℝ) : ℂ)) = (k₁ : ℂ) - k₂ := by
    push_cast
    ring
  rw [← hℓ₁] at hPR₁
  -- Step 1: `kI ∈ A_C(d)`.
  have hr₁ := LinearSystem.neg_smul_one_mem_admissibleFeedback_of_isPositiveReal
    (S.complexify.loopShift ((k₁ : ℂ) • 1)) hPR₁
  rw [neg_neg] at hr₁
  have hKc : (((k₁ + k₂) / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) ∈
      admissibleFeedback S.complexify.D := by
    have h := (mem_admissibleFeedback_inv_mul_iff hK₁).mp hr₁
    rwa [← add_smul, show (k₁ : ℂ) + (((k₂ - k₁) / 2 : ℝ) : ℂ) = (((k₁ + k₂) / 2 : ℝ) : ℂ) by
      push_cast; ring] at h
  -- Step 2: Lemma 3.2.10 for the system shifted by `k`, with `ℓ := −r`.
  have hℓ : (-(((k₂ - k₁) / 2 : ℝ) : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ) ∈
      admissibleFeedback (S.complexify.loopShift ((((k₁ + k₂) / 2 : ℝ) : ℂ) • 1)).D := by
    refine (mem_admissibleFeedback_inv_mul_iff hKc).mpr ?_
    rwa [← add_smul, show (((k₁ + k₂) / 2 : ℝ) : ℂ) + -(((k₂ - k₁) / 2 : ℝ) : ℂ) = k₁ by
      push_cast; ring]
  have hℓ0 : (-(((k₂ - k₁) / 2 : ℝ) : ℂ)) ≠ 0 := by
    rw [neg_ne_zero, Complex.ofReal_ne_zero]
    exact hr.ne'
  have hshift : (S.complexify.loopShift ((((k₁ + k₂) / 2 : ℝ) : ℂ) • 1)).loopShift
      ((-(((k₂ - k₁) / 2 : ℝ) : ℂ)) • 1) = S.complexify.loopShift ((k₁ : ℂ) • 1) := by
    rw [S.complexify.loopShift_loopShift hKc hℓ, ← add_smul,
      show (((k₁ + k₂) / 2 : ℝ) : ℂ) + -(((k₂ - k₁) / 2 : ℝ) : ℂ) = k₁ by push_cast; ring]
  have hG : hInfNorm (S.complexify.loopShift ((((k₁ + k₂) / 2 : ℝ) : ℂ) • 1)).transferFunction ≤
      ENNReal.ofReal (1 / ((k₂ - k₁) / 2)) := by
    have := ((S.complexify.loopShift ((((k₁ + k₂) / 2 : ℝ) : ℂ) • 1)).hInfNorm_le_iff_isPositiveReal
      hℓ0 hℓ).mpr (by rw [hshift]; exact hPR₁)
    rwa [norm_neg, Complex.norm_of_nonneg hr.le] at this
  -- Step 3: `A_k` is Schur stable, by the bounded real lemma.
  have hstab : SchurStable (S.complexify.loopShift ((((k₁ + k₂) / 2 : ℝ) : ℂ) • 1)).A := by
    refine hBRL.schurStable_of_ne_top _
      ((S.complexify.stabilizable_loopShift_iff hKc).mpr hS.complexify)
      ((S.complexify.detectable_loopShift_iff hKc).mpr hD.complexify) ?_
    rw [LinearSystem.complexify_complex]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hG
  -- Proposition 3.2.12, (b) ⇒ (a): `B_C(k, r) ⊆ S_C(g)`.
  have hball : Metric.ball ((((k₁ + k₂) / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
      ((k₂ - k₁) / 2) ⊆ S.stabilizingFeedback :=
    (S.ball_subset_stabilizingFeedback_iff_hInfNorm_le _ hr).mpr
      ⟨LinearSystem.mem_stabilizingFeedback.mpr ⟨hKc, hstab⟩, hG⟩
  -- Theorem 5.3.1 with `K = kI`.
  have hKmap : (((k₁ + k₂) / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).map (toComplex ℝ) =
      (((k₁ + k₂) / 2 : ℝ) : ℂ) • 1 := by
    rw [Matrix.map_smul' _ _ _ (map_mul (toComplex ℝ)),
      Matrix.map_one (toComplex ℝ) (map_zero _) (map_one _), toComplex_real,
      Complex.ofRealHom_eq_coe]
  rw [← hKmap] at hball hz₀
  obtain ⟨-, hz₀'⟩ := norm_loopShift_D_lt_of_lt_hInfNorm S _ hr hball hz₀
  obtain ⟨α, hα, hfα⟩ := hf
  exact hBRL.isISS hS hD hr hball hz₀' ⟨α, hα, norm_sub_le_of_sector hf0 hα.toIsClassK hfα⟩

end LureStability
