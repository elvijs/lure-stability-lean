module

public import LureStability.LeftInverse
public import LureStability.MinimalSystems
public import LureStability.PositiveReal

/-!
# The "standard" circle criterion: the system of its proof

The proof of Proposition 4.3.2 (p. 52) writes `K₁ = K + L` and `K₂ = K − L`, with
`K := ½(K₁ + K₂)` and `L := ½(K₁ − K₂)`, and `L` injective. It applies Proposition 4.2.9 to the
system `T := (A_{K₁}, B_{K₁}, LC_{K₁}, LD_{K₁})`, whose transfer function is `LG^{K₁}`, with
feedback `−LL♯` and radius `1`. This file proves what that application needs, in
`BoundedRealLemma.ball_subset_stabilizingFeedback_of_isPositiveReal`:

* `T` is controllable and observable (`LinearSystem.Observable.mapOutput`). Finding F19: the thesis
  checks only that `T` is stabilizable and detectable, but Proposition 4.2.9 needs it
  controllable and observable. Both hold: loop shifting preserves them, and observability of
  `(A_{K₁}, C_{K₁})` passes to `(A_{K₁}, LC_{K₁})` because `L` is injective.
* Shifting `T` by `−LL♯` gives `(A_K, B_K, LC_K, LD_K)`
  (`LinearSystem.loopShift_mapOutput_neg_mul_sharp`). So `T` shifted by `−LL♯` has feedthrough
  `LD^K`, transfer function `LG^K` and state matrix `A_K`.
* `B_C(−LL♯, 1) ⊆ S_C(T)`. Away from finitely many points,
  `(I − K₂G)(I − K₁G)⁻¹ = I + 2LG^{K₁}`
  (`LinearSystem.isPositiveReal_mul_loopShift_of_isPositiveReal`), so positive realness gives:
  - `I + LD^{K₁}` is invertible, from its value at infinity
    (`LinearSystem.isUnit_det_one_add_mul_D_of_isPositiveReal`). So `K = K₁ − L ∈ A_C(D)`, and
    `−LL♯ ∈ A_C(LD^{K₁})` (`LinearSystem.neg_mul_sharp_mem_admissibleFeedback`).
  - `‖LG^K‖_H∞ ≤ 1`, since `LG^K = N(I + N)⁻¹` with `N := LG^{K₁}`, and `I + 2N` has positive
    semi-definite Hermitian part (`norm_mul_inv_one_add_le_one`,
    `LinearSystem.hInfNorm_mul_loopShift_neg_le_one`).
  - `A_K` is Schur stable. The thesis defines `S_C` through `H∞`, but Lean's `S_C` asks for
    this. For a controllable and observable system with `‖G‖_H∞ < ∞`, the bounded real lemma
    gives it (`BoundedRealLemma.schurStable_of_minimal`).
  Lemma 3.2.7 then gives the ball condition.

`LinearSystem.mapOutput` builds `(A, B, XC, Y + XD)`.
-/

@[expose] public section

open Filter Matrix RCLike Topology
open scoped ComplexOrder ENNReal InnerProductSpace Matrix.Norms.L2Operator NNReal

namespace LureStability

variable {𝕜 : Type*} [RCLike 𝕜] {m n p : ℕ}

/-- Admissibility is preserved by complexification: `det((I − DK) ↦ ℂ)` is the image of
`det(I − DK)`. -/
theorem map_mem_admissibleFeedback {D : Matrix (Fin p) (Fin m) 𝕜} {K : Matrix (Fin m) (Fin p) 𝕜}
    (h : K ∈ admissibleFeedback D) :
    K.map (toComplex 𝕜) ∈ admissibleFeedback (D.map (toComplex 𝕜)) := by
  rw [mem_admissibleFeedback] at h ⊢
  rw [← map_toComplex_one_sub_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact (map_ne_zero (toComplex 𝕜)).mpr h

/-- If `I + 2N` has positive semi-definite Hermitian part, then `I + N` is invertible and
`‖N(I + N)⁻¹‖ ≤ 1`. This is Lemma 2.2.10 for a single matrix `M := I + 2N`: `I + M = 2(I + N)` and
`(I − M)(I + M)⁻¹ = −N(I + N)⁻¹`. -/
theorem norm_mul_inv_one_add_le_one {N : Matrix (Fin m) (Fin m) ℂ}
    (h : ((1 + (2 : ℂ) • N)ᴴ + (1 + (2 : ℂ) • N)).PosSemidef) :
    IsUnit (1 + N).det ∧ ‖N * (1 + N)⁻¹‖ ≤ 1 := by
  obtain ⟨hU, hle⟩ := (posSemidef_conjTranspose_add_iff_cayley _).mp h
  have h2 : (1 : Matrix (Fin m) (Fin m) ℂ) + (1 + (2 : ℂ) • N) = (2 : ℂ) • (1 + N) := by
    rw [smul_add, two_smul ℂ (1 : Matrix (Fin m) (Fin m) ℂ)]
    abel
  have hm : (1 : Matrix (Fin m) (Fin m) ℂ) - (1 + (2 : ℂ) • N) = -((2 : ℂ) • N) :=
    sub_add_cancel_left _ _
  rw [h2, det_smul] at hU
  have hU' : IsUnit (1 + N).det := isUnit_of_mul_isUnit_right hU
  have hinv : ((2 : ℂ) • (1 + N))⁻¹ = (2 : ℂ)⁻¹ • (1 + N)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0),
      one_smul, mul_nonsing_inv _ hU']
  refine ⟨hU', ?_⟩
  rwa [h2, hm, hinv, Matrix.neg_mul, norm_neg, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_inv_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul] at hle

/-- Part of Lemma 3.2.2 for controllable and observable systems, from the bounded real lemma: if
`‖G‖_H∞ < ∞`, then `A` is Schur stable. Lemma 2.2.6 in its general form, with
`ρ := 1/(‖G‖_H∞ + 1)`, gives `P ≥ 0` with `V(Aξ) − V(ξ) ≤ −ρ²‖Cξ‖²`. If `Av = zv` with `v ≠ 0` and
`|z| ≥ 1`, then `Cv = 0`, so `CAᵏv = zᵏCv = 0` for all `k`, against observability. -/
theorem BoundedRealLemma.schurStable_of_minimal (hBRL : BoundedRealLemma)
    (S : LinearSystem 𝕜 m n p) (hC : S.Controllable) (hO : S.Observable)
    (hG : hInfNorm S.complexify.transferFunction ≠ ⊤) : SchurStable S.A := by
  have hg0 : 0 ≤ (hInfNorm S.complexify.transferFunction).toReal := ENNReal.toReal_nonneg
  have hg : 0 < (hInfNorm S.complexify.transferFunction).toReal + 1 := by linarith
  have hTT := S.complexify.complexify_complex
  obtain ⟨P, hP, -, hdiss⟩ := hBRL.exists_storage_of_minimal_of_le S.complexify hC.complexify
    hO.complexify (one_div_pos.mpr hg)
    (by
      rw [hTT, one_div_one_div]
      exact (ENNReal.ofReal_toReal hG).symm.le.trans
        (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)))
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
  -- Then `CAᵏv = zᵏCv = 0` for every `k`, so `v = 0` by observability.
  have hpow : ∀ k : ℕ, (S.complexify.A ^ k) *ᵥ v = z ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' S.complexify.A, ← mulVec_mulVec, ih, mulVec_smul, ← hv, smul_smul, ← pow_succ]
  exact hv0 (LinearSystem.observable_iff.mp hO.complexify v fun k ↦ by
    rw [← mulVec_mulVec, hpow, mulVec_smul, hCv, smul_zero])

namespace LinearSystem

theorem complexify_mapOutput (T : LinearSystem 𝕜 m n p) {q : ℕ} (X : Matrix (Fin q) (Fin p) 𝕜)
    (Y : Matrix (Fin q) (Fin m) 𝕜) :
    (T.mapOutput X Y).complexify =
      T.complexify.mapOutput (X.map (toComplex 𝕜)) (Y.map (toComplex 𝕜)) := by
  simp only [complexify, mapOutput]
  rw [Matrix.map_mul, Matrix.map_add _ (map_add (toComplex 𝕜)), Matrix.map_mul]

/-- `(A, B, XC, Y + XD)` is controllable if `(A, B, C, D)` is: `A` and `B` are unchanged. -/
theorem Controllable.mapOutput {T : LinearSystem 𝕜 m n p} (h : T.Controllable) {q : ℕ}
    (X : Matrix (Fin q) (Fin p) 𝕜) (Y : Matrix (Fin q) (Fin m) 𝕜) :
    (T.mapOutput X Y).Controllable :=
  h

/-- `(A, B, XC, Y + XD)` is observable if `(A, B, C, D)` is and `X` is injective: `XCAᵏξ = 0`
gives `CAᵏξ = 0`. -/
theorem Observable.mapOutput {T : LinearSystem 𝕜 m n p} (h : T.Observable) {q : ℕ}
    {X : Matrix (Fin q) (Fin p) 𝕜} (hX : Function.Injective (toEuclideanLin X))
    (Y : Matrix (Fin q) (Fin m) 𝕜) : (T.mapOutput X Y).Observable := by
  rw [observable_iff] at h ⊢
  refine fun ξ hξ ↦ h ξ fun k ↦ ?_
  have hk := hξ k
  rw [mapOutput_C, mapOutput_A, Matrix.mul_assoc, ← mulVec_mulVec] at hk
  have h0 := (injective_iff_map_eq_zero (toEuclideanLin X)).mp hX
    (WithLp.toLp 2 ((T.C * T.A ^ k) *ᵥ ξ))
    (by rw [toLpLin_apply, WithLp.ofLp_toLp, hk, WithLp.toLp_zero])
  simpa using congrArg WithLp.ofLp h0

/-- If `I + 2XG` is positive real, then `I + XD` is invertible: at infinity `G` tends to `D`, so
`I + 2XD` has positive semi-definite Hermitian part. -/
theorem isUnit_det_one_add_mul_D_of_isPositiveReal (T : LinearSystem ℂ m n p)
    {X : Matrix (Fin m) (Fin p) ℂ}
    (h : IsPositiveReal fun z ↦ 1 + (2 : ℂ) • (X * T.transferFunction z)) :
    IsUnit (1 + X * T.D).det := by
  have hcont : Continuous fun M : Matrix (Fin p) (Fin m) ℂ ↦ 1 + (2 : ℂ) • (X * M) := by
    fun_prop
  have hlim := (hcont.tendsto T.D).comp T.tendsto_transferFunction_cobounded
  have hfar : ∀ᶠ z in Bornology.cobounded ℂ, 1 < ‖z‖ :=
    tendsto_norm_cobounded_atTop.eventually_gt_atTop 1
  have hD : ((1 + (2 : ℂ) • (X * T.D))ᴴ + (1 + (2 : ℂ) • (X * T.D))).PosSemidef :=
    isClosed_setOf_posSemidef_conjTranspose_add.mem_of_tendsto hlim (hfar.mono fun z hz ↦ h z hz)
  exact (norm_mul_inv_one_add_le_one hD).1

/-- For `K₁ ∈ A_C(D)` and `K₁ − K₂ = 2L`: if `(I − K₂G)(I − K₁G)⁻¹` is positive real, then so is
`I + 2LG^{K₁}`. Away from the eigenvalues of `A` and `A_{K₁}`, `G(I − K₁G)⁻¹ = G^{K₁}`, so
`(I − K₂G)(I − K₁G)⁻¹ = ((I − K₁G) + 2LG)(I − K₁G)⁻¹ = I + 2LG^{K₁}`. The right-hand side is the
transfer function of `(A_{K₁}, B_{K₁}, 2LC_{K₁}, I + 2LD_{K₁})`, so it extends to the remaining
points. -/
theorem isPositiveReal_mul_loopShift_of_isPositiveReal (T : LinearSystem ℂ m n p)
    {K₁ K₂ L : Matrix (Fin m) (Fin p) ℂ} (hKL : K₁ - K₂ = (2 : ℂ) • L)
    (hK₁ : K₁ ∈ admissibleFeedback T.D)
    (h : IsPositiveReal fun z ↦
      (1 - K₂ * T.transferFunction z) * (1 - K₁ * T.transferFunction z)⁻¹) :
    IsPositiveReal fun z ↦ 1 + (2 : ℂ) • (L * (T.loopShift K₁).transferFunction z) := by
  have hK₂ : K₂ = K₁ - (2 : ℂ) • L := by rw [← hKL, sub_sub_cancel]
  have hZ : (spectrum ℂ T.A ∪ spectrum ℂ (T.loopShift K₁).A).Finite :=
    (Matrix.finite_spectrum _).union (Matrix.finite_spectrum _)
  have hP : ∀ w : ℂ, 1 < ‖w‖ → w ∉ spectrum ℂ T.A ∪ spectrum ℂ (T.loopShift K₁).A →
      ((((T.loopShift K₁).mapOutput ((2 : ℂ) • L) 1).transferFunction w)ᴴ +
        ((T.loopShift K₁).mapOutput ((2 : ℂ) • L) 1).transferFunction w).PosSemidef := by
    intro w hw hwZ
    have hwA : IsUnit (w • 1 - T.A).det :=
      isUnit_iff_ne_zero.mpr fun h0 ↦ hwZ (Or.inl (mem_spectrum_iff_det.mpr h0))
    have hwK : IsUnit (w • 1 - (T.loopShift K₁).A).det :=
      isUnit_iff_ne_zero.mpr fun h0 ↦ hwZ (Or.inr (mem_spectrum_iff_det.mpr h0))
    obtain ⟨hdet, hGK⟩ := T.transferFunction_loopShift hK₁ hwA hwK
    have hdet' : IsUnit (1 - K₁ * T.transferFunction w).det := by
      rwa [det_one_sub_mul_comm] at hdet
    have h1 : 1 - K₂ * T.transferFunction w =
        (1 - K₁ * T.transferFunction w) + (2 : ℂ) • (L * T.transferFunction w) := by
      rw [hK₂, Matrix.sub_mul, Matrix.smul_mul]
      abel
    have key : (1 - K₂ * T.transferFunction w) * (1 - K₁ * T.transferFunction w)⁻¹ =
        1 + (2 : ℂ) • (L * (T.loopShift K₁).transferFunction w) := by
      rw [hGK, feedbackShift, inv_one_sub_mul_mul, h1, Matrix.add_mul, mul_nonsing_inv _ hdet',
        Matrix.smul_mul, Matrix.mul_assoc]
    rw [transferFunction_mapOutput, Matrix.smul_mul, ← key]
    exact h w hw
  intro z hz
  have := ((T.loopShift K₁).mapOutput ((2 : ℂ) • L) 1).transferFunction_of_finite
    (P := fun M ↦ (Mᴴ + M).PosSemidef) isClosed_setOf_posSemidef_conjTranspose_add hZ hP hz
  rwa [transferFunction_mapOutput, Matrix.smul_mul] at this

/-- For `−X ∈ A_C(D)`: if `I + 2XG` is positive real, then `‖XG^{−X}‖_H∞ ≤ 1`. Away from the
eigenvalues of `A` and `A_{−X}`, `XG^{−X} = N(I + N)⁻¹` with `N := XG`, and
`norm_mul_inv_one_add_le_one` applies. `XG^{−X}` is the transfer function of
`(A_{−X}, B_{−X}, XC_{−X}, XD_{−X})`, so the bound extends to the remaining points. -/
theorem hInfNorm_mul_loopShift_neg_le_one (T : LinearSystem ℂ m n p)
    {X : Matrix (Fin m) (Fin p) ℂ} (hX : -X ∈ admissibleFeedback T.D)
    (h : IsPositiveReal fun z ↦ 1 + (2 : ℂ) • (X * T.transferFunction z)) :
    hInfNorm (fun z ↦ X * (T.loopShift (-X)).transferFunction z) ≤ 1 := by
  have hZ : (spectrum ℂ T.A ∪ spectrum ℂ (T.loopShift (-X)).A).Finite :=
    (Matrix.finite_spectrum _).union (Matrix.finite_spectrum _)
  have hP : ∀ w : ℂ, 1 < ‖w‖ → w ∉ spectrum ℂ T.A ∪ spectrum ℂ (T.loopShift (-X)).A →
      ‖((T.loopShift (-X)).mapOutput X 0).transferFunction w‖ ≤ 1 := by
    intro w hw hwZ
    have hwA : IsUnit (w • 1 - T.A).det :=
      isUnit_iff_ne_zero.mpr fun h0 ↦ hwZ (Or.inl (mem_spectrum_iff_det.mpr h0))
    have hwK : IsUnit (w • 1 - (T.loopShift (-X)).A).det :=
      isUnit_iff_ne_zero.mpr fun h0 ↦ hwZ (Or.inr (mem_spectrum_iff_det.mpr h0))
    obtain ⟨-, hGK⟩ := T.transferFunction_loopShift hX hwA hwK
    -- `XG^{−X} = X(I + GX)⁻¹G = XG(I + XG)⁻¹`.
    rw [transferFunction_mapOutput, zero_add, hGK, feedbackShift, inv_one_sub_mul_mul,
      Matrix.neg_mul, sub_neg_eq_add, ← Matrix.mul_assoc]
    exact (norm_mul_inv_one_add_le_one (h w hw)).2
  rw [← ENNReal.ofReal_one, hInfNorm_le_ofReal_iff zero_le_one]
  intro z hz
  have := ((T.loopShift (-X)).mapOutput X 0).transferFunction_of_finite
    (P := fun M ↦ ‖M‖ ≤ 1) (isClosed_le continuous_norm continuous_const) hZ hP hz
  rwa [transferFunction_mapOutput, zero_add] at this

/-- `−LL♯ ∈ A_C(LD^{K₁})` when `K₁ − L ∈ A_C(D)`:
`det(I + LD^{K₁}LL♯) = det(I + L♯LD^{K₁}L) = det(I + D^{K₁}L)`, and `I + D^{K₁}L` is invertible
because `−L ∈ A_C(D^{K₁})`. -/
theorem neg_mul_sharp_mem_admissibleFeedback (S : LinearSystem 𝕜 m n p)
    {K₁ L : Matrix (Fin m) (Fin p) 𝕜} (hL : Function.Injective (toEuclideanLin L))
    (hK₁ : K₁ ∈ admissibleFeedback S.D) (hK : K₁ - L ∈ admissibleFeedback S.D) :
    -(L * sharp L) ∈ admissibleFeedback ((S.loopShift K₁).mapOutput L 0).D := by
  have hK' : K₁ + -L ∈ admissibleFeedback S.D := by rwa [← sub_eq_add_neg]
  have h := (mem_admissibleFeedback_inv_mul_iff hK₁).mpr hK'
  rw [mem_admissibleFeedback, Matrix.mul_neg, sub_neg_eq_add] at h
  rw [mem_admissibleFeedback, mapOutput_D, zero_add, Matrix.mul_neg, sub_neg_eq_add,
    ← Matrix.mul_assoc, det_one_add_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    sharp_mul hL, Matrix.one_mul, loopShift_D]
  exact h

/-- The change of variables in the proof of Proposition 4.3.2: for injective `L`, shifting
`(A_{K₁}, B_{K₁}, LC_{K₁}, LD_{K₁})` by `−LL♯` gives `(A_K, B_K, LC_K, LD_K)` with `K := K₁ − L`.
If the shifted system has input `w` and output `η`, then `η = Ly` for the output `y` of
`(A_{K₁}, B_{K₁}, C_{K₁}, D_{K₁})` with input `w − LL♯η = w − Ly`, that is, of `(A, B, C, D)` with
input `w + Ky`. -/
theorem loopShift_mapOutput_neg_mul_sharp (S : LinearSystem 𝕜 m n p)
    {K₁ L : Matrix (Fin m) (Fin p) 𝕜} (hL : Function.Injective (toEuclideanLin L))
    (hK₁ : K₁ ∈ admissibleFeedback S.D) (hK : K₁ - L ∈ admissibleFeedback S.D)
    (hM : -(L * sharp L) ∈ admissibleFeedback ((S.loopShift K₁).mapOutput L 0).D) :
    ((S.loopShift K₁).mapOutput L 0).loopShift (-(L * sharp L)) =
      (S.loopShift (K₁ - L)).mapOutput L 0 := by
  refine ext_of_step fun ξ ξ' w η h ↦ ?_
  -- The equations of `(A_{K₁}, B_{K₁}, LC_{K₁}, LD_{K₁})` hold with input `w − LL♯η`.
  have h1 := (step_iff_loopShift ((S.loopShift K₁).mapOutput L 0) hM ξ ξ'
    (w + toEuclideanLin (-(L * sharp L)) η) η).mpr
  rw [add_sub_cancel_right] at h1
  obtain ⟨hx, hη⟩ := h1 h
  obtain ⟨y, hy⟩ : ∃ y, toEuclideanLin (S.loopShift K₁).C ξ +
      toEuclideanLin (S.loopShift K₁).D (w + toEuclideanLin (-(L * sharp L)) η) = y := ⟨_, rfl⟩
  rw [mapOutput_C, mapOutput_D, zero_add, toLpLin_mul_same, toLpLin_mul_same,
    LinearMap.comp_apply, LinearMap.comp_apply, ← map_add, hy] at hη
  -- So `η = Ly`, and `−LL♯η = −Ly`.
  have hMη : toEuclideanLin (-(L * sharp L)) η = -toEuclideanLin L y := by
    rw [hη, map_neg, LinearMap.neg_apply, toLpLin_mul_same, LinearMap.comp_apply,
      toEuclideanLin_sharp_apply hL]
  have hwy : w + toEuclideanLin (-(L * sharp L)) η = w - toEuclideanLin L y := by
    rw [hMη, sub_eq_add_neg]
  rw [mapOutput_A, mapOutput_B, hwy] at hx
  rw [hwy] at hy
  -- The equations of `(A, B, C, D)` hold with input `w − Ly + K₁y`.
  have h2 := (step_iff_loopShift S hK₁ ξ ξ'
    (w - toEuclideanLin L y + toEuclideanLin K₁ y) y).mpr
  rw [add_sub_cancel_right] at h2
  -- So those of `(A_K, B_K, C_K, D_K)` hold with input `w − Ly + K₁y − Ky = w`.
  have h3 := (step_iff_loopShift S hK ξ ξ' (w - toEuclideanLin L y + toEuclideanLin K₁ y) y).mp
    (h2 ⟨hx, hy.symm⟩)
  have hw : w - toEuclideanLin L y + toEuclideanLin K₁ y - toEuclideanLin (K₁ - L) y = w := by
    rw [map_sub, LinearMap.sub_apply]
    abel
  rw [hw] at h3
  obtain ⟨hx', hy'⟩ := h3
  rw [mapOutput_A, mapOutput_B, mapOutput_C, mapOutput_D, zero_add, toLpLin_mul_same,
    toLpLin_mul_same, LinearMap.comp_apply, LinearMap.comp_apply, ← map_add, ← hy']
  exact ⟨hx', hη⟩

end LinearSystem

/-- The ball condition in the proof of Proposition 4.3.2. Let `(A, B, C, D)` be controllable and
observable, `K₁ ∈ A_C(D)`, `K₁ − K₂ = 2L` with `L` injective, and `(I − K₂G)(I − K₁G)⁻¹`
positive real. Then:
* `K := K₁ − L ∈ A_C(D)`;
* `T := (A_{K₁}, B_{K₁}, LC_{K₁}, LD_{K₁})` is controllable and observable;
* `B_C(−LL♯, 1) ⊆ S_C(T)`;
* `T` shifted by `−LL♯` has feedthrough `LD^K`. -/
theorem BoundedRealLemma.ball_subset_stabilizingFeedback_of_isPositiveReal
    (hBRL : BoundedRealLemma) {S : LinearSystem 𝕜 m n p} (hC : S.Controllable)
    (hO : S.Observable) {K₁ K₂ L : Matrix (Fin m) (Fin p) 𝕜} (hKL : K₁ - K₂ = (2 : 𝕜) • L)
    (hL : Function.Injective (toEuclideanLin L)) (hK₁ : K₁ ∈ admissibleFeedback S.D)
    (hPR : IsPositiveReal fun z ↦ (1 - K₂.map (toComplex 𝕜) * S.complexify.transferFunction z) *
      (1 - K₁.map (toComplex 𝕜) * S.complexify.transferFunction z)⁻¹) :
    K₁ - L ∈ admissibleFeedback S.D ∧ ((S.loopShift K₁).mapOutput L 0).Controllable ∧
      ((S.loopShift K₁).mapOutput L 0).Observable ∧
      Metric.ball ((-(L * sharp L)).map (toComplex 𝕜)) 1 ⊆
        ((S.loopShift K₁).mapOutput L 0).stabilizingFeedback ∧
      (((S.loopShift K₁).mapOutput L 0).loopShift (-(L * sharp L))).D =
        L * (S.loopShift (K₁ - L)).D := by
  have hK₁c : K₁.map (toComplex 𝕜) ∈ admissibleFeedback S.complexify.D :=
    map_mem_admissibleFeedback hK₁
  have hKLc : K₁.map (toComplex 𝕜) - K₂.map (toComplex 𝕜) = (2 : ℂ) • L.map (toComplex 𝕜) := by
    rw [← Matrix.map_sub _ (map_sub (toComplex 𝕜)), hKL, two_smul,
      Matrix.map_add _ (map_add (toComplex 𝕜)), ← two_smul ℂ]
  -- `I + 2LG^{K₁}` is positive real.
  have hPR₁ := S.complexify.isPositiveReal_mul_loopShift_of_isPositiveReal hKLc hK₁c hPR
  -- `I + LD^{K₁}` is invertible, so `−L ∈ A_C(D^{K₁})` and `K = K₁ − L ∈ A_C(D)`.
  have hU := LinearSystem.isUnit_det_one_add_mul_D_of_isPositiveReal _ hPR₁
  have hLc : -L.map (toComplex 𝕜) ∈
      admissibleFeedback (S.complexify.loopShift (K₁.map (toComplex 𝕜))).D := by
    rw [mem_admissibleFeedback, Matrix.mul_neg, sub_neg_eq_add, det_one_add_mul_comm]
    exact hU.ne_zero
  have hKc : K₁.map (toComplex 𝕜) + -L.map (toComplex 𝕜) ∈ admissibleFeedback S.complexify.D :=
    (mem_admissibleFeedback_inv_mul_iff hK₁c).mp hLc
  have hK : K₁ - L ∈ admissibleFeedback S.D := by
    refine mem_admissibleFeedback_of_map ?_
    rw [Matrix.map_sub _ (map_sub (toComplex 𝕜)), sub_eq_add_neg]
    exact hKc
  -- `‖LG^K‖_H∞ ≤ 1`.
  have hG := LinearSystem.hInfNorm_mul_loopShift_neg_le_one _ hLc hPR₁
  rw [S.complexify.loopShift_loopShift hK₁c hLc] at hG
  -- The change of variables.
  have hM := S.neg_mul_sharp_mem_admissibleFeedback hL hK₁ hK
  have hid := S.loopShift_mapOutput_neg_mul_sharp hL hK₁ hK hM
  have htf : ((S.loopShift (K₁ - L)).mapOutput L 0).complexify.transferFunction =
      fun z ↦ L.map (toComplex 𝕜) * (S.complexify.loopShift
        (K₁.map (toComplex 𝕜) + -L.map (toComplex 𝕜))).transferFunction z := by
    funext z
    rw [LinearSystem.complexify_mapOutput, S.complexify_loopShift hK,
      LinearSystem.transferFunction_mapOutput, Matrix.map_zero _ (map_zero (toComplex 𝕜)), zero_add,
      Matrix.map_sub _ (map_sub (toComplex 𝕜)), sub_eq_add_neg]
  have hG' : hInfNorm ((S.loopShift (K₁ - L)).mapOutput L 0).complexify.transferFunction ≤ 1 := by
    rw [htf]
    exact hG
  -- `A_K` is Schur stable.
  have hstab : SchurStable ((S.loopShift (K₁ - L)).mapOutput L 0).A :=
    hBRL.schurStable_of_minimal _ ((hC.loopShift hK).mapOutput L 0)
      ((hO.loopShift hK).mapOutput hL 0) (ne_top_of_le_ne_top ENNReal.one_ne_top hG')
  -- Lemma 3.2.7.
  have hball : Metric.ball ((-(L * sharp L)).map (toComplex 𝕜)) 1 ⊆
      ((S.loopShift K₁).mapOutput L 0).stabilizingFeedback := by
    refine (((S.loopShift K₁).mapOutput L 0).ball_subset_stabilizingFeedback_iff_hInfNorm_le _
      one_pos).mpr
        ⟨LinearSystem.mem_stabilizingFeedback.mpr ⟨map_mem_admissibleFeedback hM, ?_⟩, ?_⟩
    · rw [← LinearSystem.complexify_loopShift _ hM, hid]
      exact schurStable_map_toComplex.mpr hstab
    · rw [← LinearSystem.complexify_loopShift _ hM, hid, div_one, ENNReal.ofReal_one]
      exact hG'
  refine ⟨hK, (hC.loopShift hK₁).mapOutput L 0, (hO.loopShift hK₁).mapOutput hL 0, hball, ?_⟩
  rw [hid, LinearSystem.mapOutput_D, zero_add]

end LureStability
