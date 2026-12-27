module

public import LureStability.BallCondition
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.TFAE
public import Mathlib.Topology.Instances.Matrix

/-!
# Positive real transfer functions

* Definition 2.2.7 (p. 25): `IsPositiveReal`, `IsStrictlyPositiveReal` and
  `IsStronglyPositiveReal`.
* Lemma 2.2.10 (p. 25): `isPositiveReal_iff`, from its pointwise form
  `posSemidef_conjTranspose_add_iff_cayley`.
* Corollary 3.2.11 (p. 38): `LinearSystem.hInfNorm_mul_le_one_iff_isPositiveReal`.
* Lemma 3.2.10 (p. 38): `LinearSystem.hInfNorm_le_iff_isPositiveReal`, the case `K = λI`.
* Proposition 3.2.12 (p. 38): `LinearSystem.ball_subset_stabilizingFeedback_tfae`.

Lean's `G(z)` is defined for every `z`; at an eigenvalue of `A` it is `D`. Definition 2.2.7 asks
`G(z)* + G(z) ≥ 0` at every `|z| > 1` that is not a pole of `G`, and `IsPositiveReal` asks it at
every `|z| > 1`. For a transfer function the two agree. The condition is closed; it holds away
from the finitely many eigenvalues of `A`; and `D` is the limit of `G` at infinity.

Lemma 2.2.10 asks `I + G` to be invertible. Lean reads this pointwise: `I + G(z)` is invertible
for every `|z| > 1`. The lemma then follows from its form for a single matrix `M`. By
`‖(I + M)x‖² − ‖(I − M)x‖² = 4 Re ⟪x, Mx⟫`, `M* + M ≥ 0` exactly when `I + M` is invertible and
`‖(I − M)(I + M)⁻¹‖ ≤ 1`.

For Corollary 3.2.11 the thesis gives no proof ("the same technique"). Away from the eigenvalues
of `A` and `A_K`, `KG^K(z) = N(I − N)⁻¹` with `N := KG(z)`, and the Cayley transform of
`I + 2N(I − N)⁻¹` is `−N` (`cayley_one_add_two_smul`). So `‖KG(z)‖ ≤ 1` exactly when
`I + 2KG^K(z)` has positive semi-definite Hermitian part. Both conditions are closed conditions on
the transfer function of a system: `KG` is that of `(A, B, KC, KD)`, and `I + 2KG^K` that of
`(A_K, B_K, 2KC_K, I + 2KD_K)` (`LinearSystem.mapOutput`). So each extends to the finitely many
remaining points (`LinearSystem.transferFunction_of_finite`).

Lemma 3.2.10 and Corollary 3.2.11 are stated for complex systems. For `F = ℝ` apply them to the
complexified system, whose transfer function is the thesis's `G`. In Proposition 3.2.12, (b) and
(c) include `K ∈ S_C(G)`, as in Lemma 3.2.7: Lean's `S_C(G)` asks `A_K` to be Schur stable, which
the transfer function does not see. The thesis's `λI + K` is `K + ℓ • 1`, and `λ` is `ℓ` (in Lean,
`λ` is a keyword).
-/

@[expose] public section

open Filter Matrix RCLike Topology
open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator ENNReal

namespace LureStability

variable {𝕜 : Type*} [RCLike 𝕜] {m n p : ℕ}

/-- Definition 2.2.7: `G` is positive real if `G(z)* + G(z) ≥ 0` for all `|z| > 1`. -/
def IsPositiveReal (G : ℂ → Matrix (Fin m) (Fin m) ℂ) : Prop :=
  ∀ z : ℂ, 1 < ‖z‖ → ((G z)ᴴ + G z).PosSemidef

/-- Definition 2.2.7: `G` is strictly positive real if `z ↦ G(ρz)` is positive real for some
`ρ > 1`. -/
def IsStrictlyPositiveReal (G : ℂ → Matrix (Fin m) (Fin m) ℂ) : Prop :=
  ∃ ρ : ℝ, 1 < ρ ∧ IsPositiveReal fun z ↦ G (ρ * z)

/-- Definition 2.2.7: `G` is strongly positive real if it is strictly positive real and
`D* + D > 0`, where `D := lim_{|z| → ∞} G(z)`. -/
def IsStronglyPositiveReal (G : ℂ → Matrix (Fin m) (Fin m) ℂ) : Prop :=
  IsStrictlyPositiveReal G ∧
    ∃ D : Matrix (Fin m) (Fin m) ℂ, Tendsto G (Bornology.cobounded ℂ) (𝓝 D) ∧ (Dᴴ + D).PosDef

/-- `M* + M ≥ 0` exactly when `Re ⟪x, Mx⟫ ≥ 0` for all `x`. -/
theorem posSemidef_conjTranspose_add_iff (M : Matrix (Fin m) (Fin m) ℂ) :
    (Mᴴ + M).PosSemidef ↔ ∀ x : EuclideanSpace ℂ (Fin m), 0 ≤ re ⟪x, toEuclideanLin M x⟫_ℂ := by
  have key : ∀ x : EuclideanSpace ℂ (Fin m),
      re ⟪x, toEuclideanLin (Mᴴ + M) x⟫_ℂ = 2 * re ⟪x, toEuclideanLin M x⟫_ℂ := fun x ↦ by
    rw [map_add, LinearMap.add_apply, inner_add_right, map_add,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
      inner_re_symm]
    ring
  constructor
  · intro h x
    have := (isPositive_toEuclideanLin_iff.mpr h).re_inner_nonneg_right x
    rw [key] at this
    linarith
  · intro h
    refine isPositive_toEuclideanLin_iff.mp ⟨?_, fun x ↦ ?_⟩
    · refine isSymmetric_toEuclideanLin_iff.mpr ?_
      change (Mᴴ + M)ᴴ = Mᴴ + M
      rw [conjTranspose_add, conjTranspose_conjTranspose, add_comm]
    · rw [inner_re_symm, key]
      linarith [h x]

/-- `‖(I + M)x‖² − ‖(I − M)x‖² = 4 Re ⟪x, Mx⟫`. -/
theorem norm_one_add_sq_sub_norm_one_sub_sq (M : Matrix (Fin m) (Fin m) ℂ)
    (x : EuclideanSpace ℂ (Fin m)) :
    ‖toEuclideanLin (1 + M) x‖ ^ 2 - ‖toEuclideanLin (1 - M) x‖ ^ 2 =
      4 * re ⟪x, toEuclideanLin M x⟫_ℂ := by
  rw [map_add, map_sub, toLpLin_one, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
    norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ)]
  ring

/-- If `det A = 0`, then `Aξ = 0` for some `ξ ≠ 0`. -/
theorem exists_ne_zero_toEuclideanLin_eq_zero {A : Matrix (Fin m) (Fin m) ℂ} (h : A.det = 0) :
    ∃ ξ : EuclideanSpace ℂ (Fin m), ξ ≠ 0 ∧ toEuclideanLin A ξ = 0 := by
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.mpr h
  exact ⟨WithLp.toLp 2 v, fun h0 ↦ hv0 (congrArg WithLp.ofLp h0), by
    rw [toLpLin_toLp, toLin'_apply, hv, WithLp.toLp_zero]⟩

/-- Lemma 2.2.10 for a single matrix: `M* + M ≥ 0` exactly when `I + M` is invertible and its
Cayley transform has norm at most `1`, `‖(I − M)(I + M)⁻¹‖ ≤ 1`. -/
theorem posSemidef_conjTranspose_add_iff_cayley (M : Matrix (Fin m) (Fin m) ℂ) :
    (Mᴴ + M).PosSemidef ↔ IsUnit (1 + M).det ∧ ‖(1 - M) * (1 + M)⁻¹‖ ≤ 1 := by
  rw [posSemidef_conjTranspose_add_iff]
  constructor
  · intro h
    have hdet : IsUnit (1 + M).det := by
      refine isUnit_iff_ne_zero.mpr fun h0 ↦ ?_
      obtain ⟨ξ, hξ0, hξ⟩ := exists_ne_zero_toEuclideanLin_eq_zero h0
      have h2 := norm_one_add_sq_sub_norm_one_sub_sq M ξ
      rw [hξ, norm_zero] at h2
      have h3 : ‖toEuclideanLin (1 - M) ξ‖ = 0 := by
        nlinarith [h ξ, norm_nonneg (toEuclideanLin (1 - M) ξ),
          sq_nonneg ‖toEuclideanLin (1 - M) ξ‖]
      -- `(I + M)ξ + (I − M)ξ = 2ξ`.
      have h4 : toEuclideanLin (1 + M) ξ + toEuclideanLin (1 - M) ξ = (2 : ℂ) • ξ := by
        rw [map_add, map_sub, toLpLin_one, LinearMap.add_apply, LinearMap.sub_apply,
          LinearMap.id_apply, two_smul]
        abel
      rw [hξ, norm_eq_zero.mp h3, add_zero] at h4
      exact hξ0 ((smul_eq_zero.mp h4.symm).resolve_left two_ne_zero)
    refine ⟨hdet, (l2_opNorm_le_iff _ zero_le_one).mpr fun y ↦ ?_⟩
    -- With `x := (I + M)⁻¹y`, `(I + M)x = y`.
    obtain ⟨x, hx⟩ : ∃ x, x = toEuclideanLin (1 + M)⁻¹ y := ⟨_, rfl⟩
    have hxy : toEuclideanLin (1 + M) x = y := by
      rw [hx, ← LinearMap.comp_apply, ← toLpLin_mul_same, mul_nonsing_inv _ hdet, toLpLin_one,
        LinearMap.id_apply]
    have h2 := norm_one_add_sq_sub_norm_one_sub_sq M x
    rw [hxy] at h2
    rw [toLpLin_mul_same, LinearMap.comp_apply, ← hx, one_mul]
    have h3 : ‖toEuclideanLin (1 - M) x‖ ^ 2 ≤ ‖y‖ ^ 2 := by linarith [h x]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h3
  · rintro ⟨hdet, hF⟩ x
    have h1 : toEuclideanLin ((1 - M) * (1 + M)⁻¹) (toEuclideanLin (1 + M) x) =
        toEuclideanLin (1 - M) x := by
      rw [← LinearMap.comp_apply, ← toLpLin_mul_same, Matrix.mul_assoc, nonsing_inv_mul _ hdet,
        Matrix.mul_one]
    have h2 : ‖toEuclideanLin (1 - M) x‖ ≤ ‖toEuclideanLin (1 + M) x‖ := by
      rw [← h1]
      exact (norm_toEuclideanLin_apply_le _ _).trans
        ((mul_le_mul_of_nonneg_right hF (norm_nonneg _)).trans_eq (one_mul _))
    have h3 := norm_one_add_sq_sub_norm_one_sub_sq M x
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h2 2]

/-- Lemma 2.2.10: `G` is positive real exactly when `I + G(z)` is invertible for all `|z| > 1` and
`‖(I − G)(I + G)⁻¹‖_H∞ ≤ 1`. -/
theorem isPositiveReal_iff (G : ℂ → Matrix (Fin m) (Fin m) ℂ) :
    IsPositiveReal G ↔ (∀ z : ℂ, 1 < ‖z‖ → IsUnit (1 + G z).det) ∧
      hInfNorm (fun z ↦ (1 - G z) * (1 + G z)⁻¹) ≤ 1 := by
  rw [← ENNReal.ofReal_one, hInfNorm_le_ofReal_iff zero_le_one]
  simp only [IsPositiveReal, posSemidef_conjTranspose_add_iff_cayley]
  exact ⟨fun h ↦ ⟨fun z hz ↦ (h z hz).1, fun z hz ↦ (h z hz).2⟩,
    fun h z hz ↦ ⟨h.1 z hz, h.2 z hz⟩⟩

/-- Positive semi-definite Hermitian part is a closed condition. -/
theorem isClosed_setOf_posSemidef_conjTranspose_add :
    IsClosed {M : Matrix (Fin m) (Fin m) ℂ | (Mᴴ + M).PosSemidef} :=
  isClosed_setOfPred_posSemidef.preimage (continuous_id.matrix_conjTranspose.add continuous_id)

/-- The Cayley transform of `F := I + 2N(I − N)⁻¹`: if `I − N` is invertible, then `I + F` is
invertible and `(I − F)(I + F)⁻¹ = −N`. -/
theorem cayley_one_add_two_smul {N : Matrix (Fin m) (Fin m) ℂ} (hN : IsUnit (1 - N).det) :
    IsUnit (1 + (1 + (2 : ℂ) • (N * (1 - N)⁻¹))).det ∧
      (1 - (1 + (2 : ℂ) • (N * (1 - N)⁻¹))) * (1 + (1 + (2 : ℂ) • (N * (1 - N)⁻¹)))⁻¹ =
        -N := by
  have h1 : (1 - N) * (1 - N)⁻¹ = 1 := mul_nonsing_inv _ hN
  have h2 : (1 - N)⁻¹ * (1 - N) = 1 := nonsing_inv_mul _ hN
  rw [Matrix.sub_mul, Matrix.one_mul] at h1
  have hNU : N * (1 - N)⁻¹ = (1 - N)⁻¹ - 1 :=
    calc N * (1 - N)⁻¹ = (1 - N)⁻¹ - ((1 - N)⁻¹ - N * (1 - N)⁻¹) := by abel
      _ = (1 - N)⁻¹ - 1 := by rw [h1]
  have hplus : 1 + (1 + (2 : ℂ) • (N * (1 - N)⁻¹)) = (2 : ℂ) • (1 - N)⁻¹ := by
    rw [hNU, smul_sub, two_smul ℂ (1 : Matrix (Fin m) (Fin m) ℂ)]
    abel
  have hminus : 1 - (1 + (2 : ℂ) • (N * (1 - N)⁻¹)) = (2 : ℂ) • (1 - (1 - N)⁻¹) := by
    rw [hNU, smul_sub, smul_sub, two_smul ℂ (1 : Matrix (Fin m) (Fin m) ℂ)]
    abel
  have hright : (2 : ℂ) • (1 - N)⁻¹ * ((2 : ℂ)⁻¹ • (1 - N)) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h2,
      mul_inv_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul]
  refine ⟨by rw [hplus]; exact isUnit_det_of_right_inverse hright, ?_⟩
  rw [hminus, hplus, Matrix.inv_eq_right_inv hright, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_inv_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul, Matrix.sub_mul, Matrix.one_mul, h2]
  abel

/-- For `r > 0` and a square `D`, some `|ℓ| = r` has `ℓI ∈ A_C(D)`. `det(I − ℓD) = 0` only when
`1/ℓ` is an eigenvalue of `D`, and the circle `|ℓ| = r` is infinite. -/
theorem exists_norm_eq_smul_one_mem_admissibleFeedback (D : Matrix (Fin m) (Fin m) ℂ) {r : ℝ}
    (hr : 0 < r) :
    ∃ ℓ : ℂ, ‖ℓ‖ = r ∧ ℓ • (1 : Matrix (Fin m) (Fin m) ℂ) ∈ admissibleFeedback D := by
  have hinj : Set.InjOn (fun θ : ℝ ↦ (r : ℂ) * Complex.exp (θ * Complex.I))
      (Set.Icc 0 Real.pi) := fun θ₁ h₁ θ₂ h₂ h ↦ by
    refine Real.injOn_cos h₁ h₂ ?_
    have := congrArg Complex.re h
    simp only [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at this
    exact mul_left_cancel₀ hr.ne' this
  have hsub : (fun θ : ℝ ↦ (r : ℂ) * Complex.exp (θ * Complex.I)) '' Set.Icc 0 Real.pi ⊆
      Metric.sphere 0 r := by
    rintro _ ⟨θ, -, rfl⟩
    simp only [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hinf := Set.Infinite.image hinj (Set.Icc_infinite Real.pi_pos)
  obtain ⟨ℓ, hℓs, hℓ⟩ := hinf.exists_notMem_finite ((Matrix.finite_spectrum D).image fun μ ↦ μ⁻¹)
  have hnorm : ‖ℓ‖ = r := mem_sphere_zero_iff_norm.mp (hsub hℓs)
  refine ⟨ℓ, hnorm, mem_admissibleFeedback.mpr fun h0 ↦ hℓ ⟨ℓ⁻¹, ?_, inv_inv ℓ⟩⟩
  have hℓ0 : ℓ ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact hr.ne')
  rw [mem_spectrum_iff_det]
  have heq : 1 - D * (ℓ • 1) = ℓ • (ℓ⁻¹ • 1 - D) := by
    rw [Matrix.mul_smul, Matrix.mul_one, smul_sub, smul_smul, mul_inv_cancel₀ hℓ0, one_smul]
  rw [heq, det_smul] at h0
  exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hℓ0)

namespace LinearSystem

/-- The system `(A, B, XC, Y + XD)`, whose transfer function is `z ↦ Y + XG(z)`. -/
@[simps]
noncomputable def mapOutput (T : LinearSystem ℂ m n p) {q : ℕ} (X : Matrix (Fin q) (Fin p) ℂ)
    (Y : Matrix (Fin q) (Fin m) ℂ) : LinearSystem ℂ m n q where
  A := T.A
  B := T.B
  C := X * T.C
  D := Y + X * T.D

theorem transferFunction_mapOutput (T : LinearSystem ℂ m n p) {q : ℕ}
    (X : Matrix (Fin q) (Fin p) ℂ) (Y : Matrix (Fin q) (Fin m) ℂ) (z : ℂ) :
    (T.mapOutput X Y).transferFunction z = Y + X * T.transferFunction z := by
  simp only [transferFunction, mapOutput_A, mapOutput_B, mapOutput_C, mapOutput_D,
    Matrix.mul_add, Matrix.mul_assoc]
  abel

/-- A closed condition on `G(z)` that holds for all `|z| > 1` outside a finite set holds for all
`|z| > 1`. Where `zI − A` is invertible, `G` is continuous at `z`. Elsewhere Lean's `G(z)` is `D`,
the limit of `G` at infinity. -/
theorem transferFunction_of_finite (T : LinearSystem ℂ m n p)
    {P : Matrix (Fin p) (Fin m) ℂ → Prop}
    (hP : IsClosed {M | P M}) {Z : Set ℂ} (hZ : Z.Finite)
    (h : ∀ z : ℂ, 1 < ‖z‖ → z ∉ Z → P (T.transferFunction z)) {z : ℂ} (hz : 1 < ‖z‖) :
    P (T.transferFunction z) := by
  by_cases hdet : IsUnit (z • 1 - T.A).det
  · have h1 : ∀ᶠ w in 𝓝[≠] z, 1 < ‖w‖ :=
      nhdsWithin_le_nhds ((isOpen_lt continuous_const continuous_norm).mem_nhds hz)
    have h2 : ∀ᶠ w in 𝓝[≠] z, w ∉ Z := by
      have h3 : ∀ᶠ w in 𝓝 z, w ∉ Z \ {z} :=
        (hZ.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds fun hz' ↦
          hz'.2 (Set.mem_singleton z)
      filter_upwards [nhdsWithin_le_nhds h3, self_mem_nhdsWithin] with w hw hwz hwZ
      exact hw ⟨hwZ, hwz⟩
    exact hP.mem_of_tendsto
      ((T.continuousAt_transferFunction hdet).tendsto.mono_left nhdsWithin_le_nhds)
      ((h1.and h2).mono fun w hw ↦ h w hw.1 hw.2)
  · have hD : T.transferFunction z = T.D := by
      rw [transferFunction, nonsing_inv_apply_not_isUnit _ hdet, Matrix.mul_zero,
        Matrix.zero_mul, zero_add]
    rw [hD]
    have h1 : ∀ᶠ w in Bornology.cobounded ℂ, 1 < ‖w‖ :=
      tendsto_norm_cobounded_atTop.eventually_gt_atTop 1
    have h2 : ∀ᶠ w in Bornology.cobounded ℂ, w ∉ Z := Bornology.isBounded_def.mp hZ.isBounded
    exact hP.mem_of_tendsto T.tendsto_transferFunction_cobounded
      ((h1.and h2).mono fun w hw ↦ h w hw.1 hw.2)

/-- Corollary 3.2.11: for `K ∈ A_C(D)`, `‖KG‖_H∞ ≤ 1` exactly when `I + 2KG^K` is positive
real. -/
theorem hInfNorm_mul_le_one_iff_isPositiveReal (T : LinearSystem ℂ m n m)
    {K : Matrix (Fin m) (Fin m) ℂ} (hK : K ∈ admissibleFeedback T.D) :
    hInfNorm (fun z ↦ K * T.transferFunction z) ≤ 1 ↔
      IsPositiveReal fun z ↦ 1 + (2 : ℂ) • (K * (T.loopShift K).transferFunction z) := by
  -- Away from `σ(A) ∪ σ(A_K)` the two conditions agree pointwise.
  have hgood : ∀ z : ℂ, z ∉ spectrum ℂ T.A ∪ spectrum ℂ (T.loopShift K).A →
      (‖K * T.transferFunction z‖ ≤ 1 ↔
        ((1 + (2 : ℂ) • (K * (T.loopShift K).transferFunction z))ᴴ +
          (1 + (2 : ℂ) • (K * (T.loopShift K).transferFunction z))).PosSemidef) := by
    intro z hz
    have hzA : IsUnit (z • 1 - T.A).det :=
      isUnit_iff_ne_zero.mpr fun h ↦ hz (Or.inl (mem_spectrum_iff_det.mpr h))
    have hzK : IsUnit (z • 1 - (T.loopShift K).A).det :=
      isUnit_iff_ne_zero.mpr fun h ↦ hz (Or.inr (mem_spectrum_iff_det.mpr h))
    obtain ⟨hdet, hGK⟩ := T.transferFunction_loopShift hK hzA hzK
    have hdetN : IsUnit (1 - K * T.transferFunction z).det := by
      rwa [det_one_sub_mul_comm] at hdet
    -- `KG^K(z) = N(I − N)⁻¹` with `N := KG(z)`.
    rw [hGK, feedbackShift, inv_one_sub_mul_mul, ← Matrix.mul_assoc,
      posSemidef_conjTranspose_add_iff_cayley]
    obtain ⟨hU, hF⟩ := cayley_one_add_two_smul hdetN
    rw [hF, norm_neg]
    exact ⟨fun h ↦ ⟨hU, h⟩, fun h ↦ h.2⟩
  have hZ : (spectrum ℂ T.A ∪ spectrum ℂ (T.loopShift K).A).Finite :=
    (Matrix.finite_spectrum _).union (Matrix.finite_spectrum _)
  rw [← ENNReal.ofReal_one, hInfNorm_le_ofReal_iff zero_le_one]
  constructor
  · -- `I + 2KG^K` is the transfer function of `(A_K, B_K, 2KC_K, I + 2KD_K)`.
    intro h
    have hP : ∀ w : ℂ, 1 < ‖w‖ → w ∉ spectrum ℂ T.A ∪ spectrum ℂ (T.loopShift K).A →
        ((((T.loopShift K).mapOutput ((2 : ℂ) • K) 1).transferFunction w)ᴴ +
          ((T.loopShift K).mapOutput ((2 : ℂ) • K) 1).transferFunction w).PosSemidef := by
      intro w hw hwZ
      rw [transferFunction_mapOutput, Matrix.smul_mul]
      exact (hgood w hwZ).mp (h w hw)
    intro z hz
    have := ((T.loopShift K).mapOutput ((2 : ℂ) • K) 1).transferFunction_of_finite
      (P := fun M ↦ (Mᴴ + M).PosSemidef) isClosed_setOf_posSemidef_conjTranspose_add hZ hP hz
    rwa [transferFunction_mapOutput, Matrix.smul_mul] at this
  · -- `KG` is the transfer function of `(A, B, KC, KD)`.
    intro h
    have hP : ∀ w : ℂ, 1 < ‖w‖ → w ∉ spectrum ℂ T.A ∪ spectrum ℂ (T.loopShift K).A →
        ‖(T.mapOutput K 0).transferFunction w‖ ≤ 1 := by
      intro w hw hwZ
      rw [transferFunction_mapOutput, zero_add]
      exact (hgood w hwZ).mpr (h w hw)
    intro z hz
    have := (T.mapOutput K 0).transferFunction_of_finite (P := fun M ↦ ‖M‖ ≤ 1)
      (isClosed_le continuous_norm continuous_const) hZ hP hz
    rwa [transferFunction_mapOutput, zero_add] at this

/-- Lemma 3.2.10: for `ℓ ≠ 0` with `ℓI ∈ A_C(D)`, `‖G‖_H∞ ≤ 1/|ℓ|` exactly when `I + 2ℓG^{ℓI}`
is positive real. -/
theorem hInfNorm_le_iff_isPositiveReal (T : LinearSystem ℂ m n m) {ℓ : ℂ} (hℓ : ℓ ≠ 0)
    (hℓK : ℓ • (1 : Matrix (Fin m) (Fin m) ℂ) ∈ admissibleFeedback T.D) :
    hInfNorm T.transferFunction ≤ ENNReal.ofReal (1 / ‖ℓ‖) ↔
      IsPositiveReal fun z ↦ 1 + (2 * ℓ) • (T.loopShift (ℓ • 1)).transferFunction z := by
  have hfun : (fun z ↦ 1 + (2 * ℓ) • (T.loopShift (ℓ • 1)).transferFunction z) =
      fun z ↦ 1 + (2 : ℂ) • ((ℓ • 1) * (T.loopShift (ℓ • 1)).transferFunction z) := by
    funext z
    rw [Matrix.smul_mul, Matrix.one_mul, smul_smul]
  rw [hfun, ← T.hInfNorm_mul_le_one_iff_isPositiveReal hℓK, ← ENNReal.ofReal_one,
    hInfNorm_le_ofReal_iff zero_le_one,
    hInfNorm_le_ofReal_iff (one_div_pos.mpr (norm_pos_iff.mpr hℓ)).le]
  refine forall₂_congr fun z _ ↦ ?_
  simp only [Matrix.smul_mul, Matrix.one_mul, norm_smul]
  rw [le_div_iff₀ (norm_pos_iff.mpr hℓ), mul_comm]

/-- Proposition 3.2.12: for a square system, `r > 0` and `K`, the following are equivalent:
(a) `B_C(K, r) ⊆ S_C(G)`; (b) `K ∈ S_C(G)` and `‖G^K‖_H∞ ≤ 1/r`; (c) `K ∈ S_C(G)`, and some
`|ℓ| = r` has `K + ℓI ∈ A_C(D)` and `I + 2ℓG^{K + ℓI}` positive real. -/
theorem ball_subset_stabilizingFeedback_tfae (S : LinearSystem 𝕜 m n m)
    (K : Matrix (Fin m) (Fin m) ℂ) {r : ℝ} (hr : 0 < r) :
    List.TFAE [Metric.ball K r ⊆ S.stabilizingFeedback,
      K ∈ S.stabilizingFeedback ∧
        hInfNorm (S.complexify.loopShift K).transferFunction ≤ ENNReal.ofReal (1 / r),
      K ∈ S.stabilizingFeedback ∧ ∃ ℓ : ℂ, ‖ℓ‖ = r ∧
        K + ℓ • 1 ∈ admissibleFeedback S.complexify.D ∧
        IsPositiveReal fun z ↦
          1 + (2 * ℓ) • (S.complexify.loopShift (K + ℓ • 1)).transferFunction z] := by
  tfae_have 1 ↔ 2 := S.ball_subset_stabilizingFeedback_iff_hInfNorm_le K hr
  tfae_have 2 ↔ 3 := by
    refine and_congr_right fun hK ↦ ?_
    have hKadm := (mem_stabilizingFeedback.mp hK).1
    constructor
    · intro hG
      obtain ⟨ℓ, hℓr, hℓ⟩ :=
        exists_norm_eq_smul_one_mem_admissibleFeedback (S.complexify.loopShift K).D hr
      have hℓ0 : ℓ ≠ 0 := norm_ne_zero_iff.mp (by rw [hℓr]; exact hr.ne')
      refine ⟨ℓ, hℓr, (mem_admissibleFeedback_inv_mul_iff hKadm).mp hℓ, ?_⟩
      rw [← S.complexify.loopShift_loopShift hKadm hℓ]
      exact ((S.complexify.loopShift K).hInfNorm_le_iff_isPositiveReal hℓ0 hℓ).mp
        (by rwa [hℓr])
    · rintro ⟨ℓ, hℓr, hKℓ, hPR⟩
      have hℓ0 : ℓ ≠ 0 := norm_ne_zero_iff.mp (by rw [hℓr]; exact hr.ne')
      have hℓ : ℓ • (1 : Matrix (Fin m) (Fin m) ℂ) ∈
          admissibleFeedback (S.complexify.loopShift K).D :=
        (mem_admissibleFeedback_inv_mul_iff hKadm).mpr hKℓ
      rw [← S.complexify.loopShift_loopShift hKadm hℓ] at hPR
      have := ((S.complexify.loopShift K).hInfNorm_le_iff_isPositiveReal hℓ0 hℓ).mpr hPR
      rwa [hℓr] at this
  tfae_finish

end LinearSystem

end LureStability
