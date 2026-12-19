module

public import LureStability.LeftInverse
public import LureStability.MinimalSystems
public import LureStability.PositiveReal
public import Mathlib.Tactic.Module

/-!
# Proposition 4.3.2: the "standard" circle criterion

* Proposition 4.3.2 (p. 52): `BoundedRealLemma.isGloballyStable_of_isPositiveReal`,
  `BoundedRealLemma.isGloballyAsymptoticallyStable_of_isPositiveReal` and
  `BoundedRealLemma.isGloballyExponentiallyStable_of_isPositiveReal`.

## The system of its proof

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

Only the Schur stability of `A_K` uses controllability and observability. The rest is in
`LinearSystem.hInfNorm_mapOutput_loopShift_le_one_of_isPositiveReal`, which gives `K ∈ A_C(D)` and
`‖LG^K‖_H∞ ≤ 1`, and `LinearSystem.ball_subset_stabilizingFeedback_mapOutput`, which gives the
ball condition once `A_K` is Schur stable. Corollary 5.5.5 uses both for stabilizable and
detectable systems.

`LinearSystem.mapOutput` builds `(A, B, XC, Y + XD)`.

## The proposition

A trajectory `(x, y)` of `(A, B, C, D, f)` gives the trajectory `(x, Ly)` of `(T, g)`, with
`g(η) := f(L♯η) − K₁L♯η` (`LinearSystem.mem_lureBehaviour_mapOutput`), and `y = L♯(Ly)`. So each
kind of stability of `(T, g)` gives the same kind for `(A, B, C, D, f)`
(`LinearSystem.isGloballyStable_of_mapOutput` and its two companions). For `ζ := L♯η`,
`g(η) + LL♯η = f(ζ) − Kζ`, and (4.3.4) reads
`‖f(ζ) − Kζ‖² = Re⟨f(ζ) − K₁ζ, f(ζ) − K₂ζ⟩ + ‖Lζ‖²` (`norm_sq_sub_add_eq`). With `‖LL♯‖ ≤ 1` and
Lemma 4.3.1 (c), each sector condition on `f` gives the matching hypothesis of Proposition 4.2.9
for `g`, with feedback `−LL♯` and radius `1`.

Deviations from the thesis's statement:

* (b) assumes `f` continuous (Finding F7) and `p ≥ 1`, as Proposition 4.2.1 (b) does.
  Continuity also gives `f(0) = 0`, which the proof uses when `L♯η = 0`.
* (b) and (c) do not assume `ker(K₁ − K₂) = {0}`; as the thesis notes, their sector conditions
  imply it.
* (c) does not assume `‖LD^K‖ < 1`, which Proposition 4.2.9 (c) does not need.
* The thesis's `⟨f(ξ) − K₁ξ, f(ξ) − K₂ξ⟩` is Lean's `⟪f ξ − K₂ξ, f ξ − K₁ξ⟫`, by the convention
  for inner products.
* Positive realness of `(I − K₂G)(I − K₁G)⁻¹` is read pointwise, with Lean's values at finitely
  many points: `0` where `I − K₁G(z)` is singular, and the limit at infinity at the eigenvalues
  of `A`. As for Corollary 5.3.4, this asks for no more than Definition 2.2.7 does.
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

/-- The first step of the ball condition in the proof of Proposition 4.3.2: if `K₁ ∈ A_C(D)`,
`K₁ − K₂ = 2L` and `(I − K₂G)(I − K₁G)⁻¹` is positive real, then `K := K₁ − L ∈ A_C(D)` and
`‖LG^K‖_H∞ ≤ 1`. -/
theorem hInfNorm_mapOutput_loopShift_le_one_of_isPositiveReal (S : LinearSystem 𝕜 m n p)
    {K₁ K₂ L : Matrix (Fin m) (Fin p) 𝕜} (hKL : K₁ - K₂ = (2 : 𝕜) • L)
    (hK₁ : K₁ ∈ admissibleFeedback S.D)
    (hPR : IsPositiveReal fun z ↦ (1 - K₂.map (toComplex 𝕜) * S.complexify.transferFunction z) *
      (1 - K₁.map (toComplex 𝕜) * S.complexify.transferFunction z)⁻¹) :
    K₁ - L ∈ admissibleFeedback S.D ∧
      hInfNorm ((S.loopShift (K₁ - L)).mapOutput L 0).complexify.transferFunction ≤ 1 := by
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
  have htf : ((S.loopShift (K₁ - L)).mapOutput L 0).complexify.transferFunction =
      fun z ↦ L.map (toComplex 𝕜) * (S.complexify.loopShift
        (K₁.map (toComplex 𝕜) + -L.map (toComplex 𝕜))).transferFunction z := by
    funext z
    rw [LinearSystem.complexify_mapOutput, S.complexify_loopShift hK,
      LinearSystem.transferFunction_mapOutput, Matrix.map_zero _ (map_zero (toComplex 𝕜)), zero_add,
      Matrix.map_sub _ (map_sub (toComplex 𝕜)), sub_eq_add_neg]
  refine ⟨hK, ?_⟩
  rw [htf]
  exact hG

/-- The second step of the ball condition in the proof of Proposition 4.3.2: let `L` be
injective, `K₁` and `K := K₁ − L` admissible, `A_K` Schur stable and `‖LG^K‖_H∞ ≤ 1`. Then
`B_C(−LL♯, 1) ⊆ S_C(T)` for `T := (A_{K₁}, B_{K₁}, LC_{K₁}, LD_{K₁})`, by Lemma 3.2.7, and `T`
shifted by `−LL♯` has feedthrough `LD^K`. -/
theorem ball_subset_stabilizingFeedback_mapOutput (S : LinearSystem 𝕜 m n p)
    {K₁ L : Matrix (Fin m) (Fin p) 𝕜} (hL : Function.Injective (toEuclideanLin L))
    (hK₁ : K₁ ∈ admissibleFeedback S.D) (hK : K₁ - L ∈ admissibleFeedback S.D)
    (hA : SchurStable (S.loopShift (K₁ - L)).A)
    (hG : hInfNorm ((S.loopShift (K₁ - L)).mapOutput L 0).complexify.transferFunction ≤ 1) :
    Metric.ball ((-(L * sharp L)).map (toComplex 𝕜)) 1 ⊆
        ((S.loopShift K₁).mapOutput L 0).stabilizingFeedback ∧
      (((S.loopShift K₁).mapOutput L 0).loopShift (-(L * sharp L))).D =
        L * (S.loopShift (K₁ - L)).D := by
  have hM := S.neg_mul_sharp_mem_admissibleFeedback hL hK₁ hK
  have hid := S.loopShift_mapOutput_neg_mul_sharp hL hK₁ hK hM
  refine ⟨?_, by rw [hid, LinearSystem.mapOutput_D, zero_add]⟩
  -- Lemma 3.2.7.
  refine (((S.loopShift K₁).mapOutput L 0).ball_subset_stabilizingFeedback_iff_hInfNorm_le _
    one_pos).mpr
      ⟨LinearSystem.mem_stabilizingFeedback.mpr ⟨map_mem_admissibleFeedback hM, ?_⟩, ?_⟩
  · rw [← LinearSystem.complexify_loopShift _ hM, hid]
    exact schurStable_map_toComplex.mpr hA
  · rw [← LinearSystem.complexify_loopShift _ hM, hid, div_one, ENNReal.ofReal_one]
    exact hG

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
  obtain ⟨hK, hG⟩ := S.hInfNorm_mapOutput_loopShift_le_one_of_isPositiveReal hKL hK₁ hPR
  -- `A_K` is Schur stable.
  have hA := hBRL.schurStable_of_minimal _ ((hC.loopShift hK).mapOutput L 0)
    ((hO.loopShift hK).mapOutput hL 0) (ne_top_of_le_ne_top ENNReal.one_ne_top hG)
  obtain ⟨hball, hD⟩ := S.ball_subset_stabilizingFeedback_mapOutput hL hK₁ hK hA hG
  exact ⟨hK, (hC.loopShift hK₁).mapOutput L 0, (hO.loopShift hK₁).mapOutput hL 0, hball, hD⟩


/-! ### Proposition 4.3.2 -/

/-- `re ⟪u + v, u − v⟫ = ‖u‖² − ‖v‖²`. -/
theorem re_inner_add_sub_eq_norm_sq_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (u v : E) : re ⟪u + v, u - v⟫_𝕜 = ‖u‖ ^ 2 - ‖v‖ ^ 2 := by
  rw [inner_add_left, inner_sub_right, inner_sub_right, map_add, map_sub, map_sub,
    inner_self_eq_norm_sq, inner_self_eq_norm_sq, inner_re_symm (𝕜 := 𝕜) v u]
  ring

/-- (4.3.4), with `w := f(ζ)`: for `K₁ − K₂ = 2L`,
`‖w − K₁ζ + Lζ‖² = Re⟨w − K₁ζ, w − K₂ζ⟩ + ‖Lζ‖²`. Here `w − K₁ζ + Lζ = w − Kζ` with
`K := K₁ − L`. -/
theorem norm_sq_sub_add_eq {K₁ K₂ L : Matrix (Fin m) (Fin p) 𝕜} (hKL : K₁ - K₂ = (2 : 𝕜) • L)
    (w : EuclideanSpace 𝕜 (Fin m)) (ζ : EuclideanSpace 𝕜 (Fin p)) :
    ‖w - toEuclideanLin K₁ ζ + toEuclideanLin L ζ‖ ^ 2 =
      re ⟪w - toEuclideanLin K₂ ζ, w - toEuclideanLin K₁ ζ⟫_𝕜 + ‖toEuclideanLin L ζ‖ ^ 2 := by
  have hK₂ : K₂ = K₁ - (2 : 𝕜) • L := by rw [← hKL, sub_sub_cancel]
  have key := re_inner_add_sub_eq_norm_sq_sub (𝕜 := 𝕜)
    (w - toEuclideanLin K₁ ζ + toEuclideanLin L ζ) (toEuclideanLin L ζ)
  have h1 : w - toEuclideanLin K₁ ζ + toEuclideanLin L ζ + toEuclideanLin L ζ =
      w - toEuclideanLin K₂ ζ := by
    rw [hK₂, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, two_smul]
    abel
  rw [add_sub_cancel_right, h1] at key
  rw [key]
  ring

/-- For `K₁ − K₂ = 2L` and `Lξ = 0`, `K₂ξ = K₁ξ`. -/
theorem apply_eq_apply_of_sub_eq_two_smul {K₁ K₂ L : Matrix (Fin m) (Fin p) 𝕜}
    (hKL : K₁ - K₂ = (2 : 𝕜) • L) {ξ : EuclideanSpace 𝕜 (Fin p)} (hξ : toEuclideanLin L ξ = 0) :
    toEuclideanLin K₂ ξ = toEuclideanLin K₁ ξ := by
  have hK₂ : K₂ = K₁ - (2 : 𝕜) • L := by rw [← hKL, sub_sub_cancel]
  rw [hK₂, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hξ, smul_zero, sub_zero]

/-- `K₁ − K₂ = 2L` for `L := ½(K₁ − K₂)`. -/
theorem sub_eq_two_smul_half (K₁ K₂ : Matrix (Fin m) (Fin p) 𝕜) :
    K₁ - K₂ = (2 : 𝕜) • ((1 / 2 : 𝕜) • (K₁ - K₂)) := by
  rw [smul_smul, show (2 : 𝕜) * (1 / 2) = 1 by norm_num, one_smul]

/-- `K₁ − L = K` for `L := ½(K₁ − K₂)` and `K := ½(K₁ + K₂)`. -/
theorem sub_half_smul_sub (K₁ K₂ : Matrix (Fin m) (Fin p) 𝕜) :
    K₁ - (1 / 2 : 𝕜) • (K₁ - K₂) = (1 / 2 : 𝕜) • (K₁ + K₂) := by
  module

/-- `g(η) + LL♯η = w − K₁ζ + Lζ` for `ζ := L♯η`, where `g(η) = w − K₁ζ`. -/
theorem sub_neg_mul_sharp_apply (K₁ L : Matrix (Fin m) (Fin p) 𝕜)
    (w η : EuclideanSpace 𝕜 (Fin m)) :
    w - toEuclideanLin K₁ (toEuclideanLin (sharp L) η) - toEuclideanLin (-(L * sharp L)) η =
      w - toEuclideanLin K₁ (toEuclideanLin (sharp L) η) +
        toEuclideanLin L (toEuclideanLin (sharp L) η) := by
  rw [map_neg, LinearMap.neg_apply, sub_neg_eq_add, toLpLin_mul_same, LinearMap.comp_apply]

/-- `‖LL♯η‖ ≤ ‖η‖`, by Lemma 4.3.1 (b). -/
theorem norm_apply_sharp_apply_le {L : Matrix (Fin m) (Fin p) 𝕜}
    (hL : Function.Injective (toEuclideanLin L)) (η : EuclideanSpace 𝕜 (Fin m)) :
    ‖toEuclideanLin L (toEuclideanLin (sharp L) η)‖ ≤ ‖η‖ := by
  rw [← LinearMap.comp_apply, ← toLpLin_mul_same]
  exact (norm_toEuclideanLin_apply_le _ η).trans
    (mul_le_of_le_one_left (norm_nonneg η) (norm_mul_sharp_le hL))

namespace LinearSystem

/-- The change of variables in the proof of Proposition 4.3.2: a trajectory `(x, y)` of
`(A, B, C, D, f)` gives the trajectory `(x, Ly)` of `(A_{K₁}, B_{K₁}, LC_{K₁}, LD_{K₁}, g)` with
`g(η) := f(L♯η) − K₁L♯η`, because `g(Ly) = f(y) − K₁y` and Lemma 3.1.4 applies. -/
theorem mem_lureBehaviour_mapOutput (S : LinearSystem 𝕜 m n p) {K₁ L : Matrix (Fin m) (Fin p) 𝕜}
    (hK₁ : K₁ ∈ admissibleFeedback S.D) (hL : Function.Injective (toEuclideanLin L))
    {f : EuclideanSpace 𝕜 (Fin p) → EuclideanSpace 𝕜 (Fin m)}
    {x : ℕ → EuclideanSpace 𝕜 (Fin n)} {y : ℕ → EuclideanSpace 𝕜 (Fin p)}
    (h : (x, y) ∈ S.lureBehaviour f) :
    (x, fun t ↦ toEuclideanLin L (y t)) ∈ ((S.loopShift K₁).mapOutput L 0).lureBehaviour
      fun η ↦ f (toEuclideanLin (sharp L) η) - toEuclideanLin K₁ (toEuclideanLin (sharp L) η) := by
  have h0 : (f ∘ y, x, y) ∈ S.behaviour := h
  have h1 := (S.mem_behaviour_loopShift_iff hK₁ (f ∘ y) x y).mp h0
  rw [mem_behaviour] at h1
  rw [mem_lureBehaviour]
  intro t
  obtain ⟨hx, hy⟩ := h1 t
  simp only [Function.comp_apply] at hx hy
  simp only [toEuclideanLin_sharp_apply hL, mapOutput_A, mapOutput_B, mapOutput_C, mapOutput_D,
    zero_add, toLpLin_mul_same, LinearMap.comp_apply]
  refine ⟨hx, ?_⟩
  rw [← map_add, ← hy]

/-- In the proof of Proposition 4.3.2, global stability of
`(A_{K₁}, B_{K₁}, LC_{K₁}, LD_{K₁}, g)` gives that of `(A, B, C, D, f)`: a trajectory `(x, y)`
gives `(x, Ly)`, and `‖y‖ = ‖L♯Ly‖ ≤ ‖L♯‖‖Ly‖`. -/
theorem isGloballyStable_of_mapOutput (S : LinearSystem 𝕜 m n p)
    {K₁ L : Matrix (Fin m) (Fin p) 𝕜} (hK₁ : K₁ ∈ admissibleFeedback S.D)
    (hL : Function.Injective (toEuclideanLin L))
    {f : EuclideanSpace 𝕜 (Fin p) → EuclideanSpace 𝕜 (Fin m)}
    (h : ((S.loopShift K₁).mapOutput L 0).IsGloballyStable fun η ↦
      f (toEuclideanLin (sharp L) η) - toEuclideanLin K₁ (toEuclideanLin (sharp L) η)) :
    S.IsGloballyStable f := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c * (1 + ‖sharp L‖), mul_pos hc (by positivity), fun x y hxy t ↦ ?_⟩
  obtain ⟨hx, hy⟩ := h x _ (S.mem_lureBehaviour_mapOutput hK₁ hL hxy) t
  have hy' : ‖toEuclideanLin L (y t)‖ ≤ c * ‖x 0‖ := hy
  have hn := norm_nonneg (sharp L)
  have hz : 0 ≤ c * ‖x 0‖ := mul_nonneg hc.le (norm_nonneg _)
  refine ⟨by nlinarith [mul_nonneg hn hz], ?_⟩
  calc ‖y t‖ = ‖toEuclideanLin (sharp L) (toEuclideanLin L (y t))‖ := by
        rw [toEuclideanLin_sharp_apply hL]
    _ ≤ ‖sharp L‖ * ‖toEuclideanLin L (y t)‖ := norm_toEuclideanLin_apply_le _ _
    _ ≤ ‖sharp L‖ * (c * ‖x 0‖) := mul_le_mul_of_nonneg_left hy' hn
    _ ≤ c * (1 + ‖sharp L‖) * ‖x 0‖ := by nlinarith [mul_nonneg hn hz]

/-- In the proof of Proposition 4.3.2, global asymptotic stability of
`(A_{K₁}, B_{K₁}, LC_{K₁}, LD_{K₁}, g)` gives that of `(A, B, C, D, f)`: `Ly → 0` gives
`y = L♯Ly → 0`. -/
theorem isGloballyAsymptoticallyStable_of_mapOutput (S : LinearSystem 𝕜 m n p)
    {K₁ L : Matrix (Fin m) (Fin p) 𝕜} (hK₁ : K₁ ∈ admissibleFeedback S.D)
    (hL : Function.Injective (toEuclideanLin L))
    {f : EuclideanSpace 𝕜 (Fin p) → EuclideanSpace 𝕜 (Fin m)}
    (h : ((S.loopShift K₁).mapOutput L 0).IsGloballyAsymptoticallyStable fun η ↦
      f (toEuclideanLin (sharp L) η) - toEuclideanLin K₁ (toEuclideanLin (sharp L) η)) :
    S.IsGloballyAsymptoticallyStable f := by
  refine ⟨S.isGloballyStable_of_mapOutput hK₁ hL h.1, fun x y hxy ↦ ?_⟩
  obtain ⟨hx, hy⟩ := h.2 x _ (S.mem_lureBehaviour_mapOutput hK₁ hL hxy)
  refine ⟨hx, ?_⟩
  have hcont : Continuous (toEuclideanLin (sharp L)) :=
    LinearMap.continuous_of_finiteDimensional _
  have h0 := (hcont.tendsto 0).comp hy
  rw [map_zero] at h0
  convert h0 using 1
  funext t
  exact (toEuclideanLin_sharp_apply hL (y t)).symm

/-- In the proof of Proposition 4.3.2, global exponential stability of
`(A_{K₁}, B_{K₁}, LC_{K₁}, LD_{K₁}, g)` gives that of `(A, B, C, D, f)`, as for global stability. -/
theorem isGloballyExponentiallyStable_of_mapOutput (S : LinearSystem 𝕜 m n p)
    {K₁ L : Matrix (Fin m) (Fin p) 𝕜} (hK₁ : K₁ ∈ admissibleFeedback S.D)
    (hL : Function.Injective (toEuclideanLin L))
    {f : EuclideanSpace 𝕜 (Fin p) → EuclideanSpace 𝕜 (Fin m)}
    (h : ((S.loopShift K₁).mapOutput L 0).IsGloballyExponentiallyStable fun η ↦
      f (toEuclideanLin (sharp L) η) - toEuclideanLin K₁ (toEuclideanLin (sharp L) η)) :
    S.IsGloballyExponentiallyStable f := by
  obtain ⟨hgs, c, hc, a, ha, h⟩ := h
  refine ⟨S.isGloballyStable_of_mapOutput hK₁ hL hgs, c * (1 + ‖sharp L‖),
    mul_pos hc (by positivity), a, ha, fun x y hxy t ↦ ?_⟩
  obtain ⟨hx, hy⟩ := h x _ (S.mem_lureBehaviour_mapOutput hK₁ hL hxy) t
  have hy' : ‖toEuclideanLin L (y t)‖ ≤ c * a ^ t * ‖x 0‖ := hy
  have hn := norm_nonneg (sharp L)
  have hz : 0 ≤ c * a ^ t * ‖x 0‖ :=
    mul_nonneg (mul_nonneg hc.le (pow_nonneg ha.1.le t)) (norm_nonneg _)
  refine ⟨by nlinarith [mul_nonneg hn hz], ?_⟩
  calc ‖y t‖ = ‖toEuclideanLin (sharp L) (toEuclideanLin L (y t))‖ := by
        rw [toEuclideanLin_sharp_apply hL]
    _ ≤ ‖sharp L‖ * ‖toEuclideanLin L (y t)‖ := norm_toEuclideanLin_apply_le _ _
    _ ≤ ‖sharp L‖ * (c * a ^ t * ‖x 0‖) := mul_le_mul_of_nonneg_left hy' hn
    _ ≤ c * (1 + ‖sharp L‖) * a ^ t * ‖x 0‖ := by nlinarith [mul_nonneg hn hz]

end LinearSystem

/-- Proposition 4.3.2 (a), the "standard" circle criterion: let `(A, B, C, D)` be controllable and
observable, `K₁ ∈ A_C(D)`, `(I − K₂G)(I − K₁G)⁻¹` positive real and `‖LD^K‖ < 1`, where
`K := ½(K₁ + K₂)` and `L := ½(K₁ − K₂)`. If `ker(K₁ − K₂) = {0}` and
`Re⟨f(ξ) − K₁ξ, f(ξ) − K₂ξ⟩ ≤ 0` for all `ξ`, then `(A, B, C, D, f)` is globally stable. -/
theorem BoundedRealLemma.isGloballyStable_of_isPositiveReal (hBRL : BoundedRealLemma)
    {S : LinearSystem 𝕜 m n p} (hC : S.Controllable) (hO : S.Observable)
    {K₁ K₂ : Matrix (Fin m) (Fin p) 𝕜} (hK₁ : K₁ ∈ admissibleFeedback S.D)
    (hPR : IsPositiveReal fun z ↦ (1 - K₂.map (toComplex 𝕜) * S.complexify.transferFunction z) *
      (1 - K₁.map (toComplex 𝕜) * S.complexify.transferFunction z)⁻¹)
    (hLD : ‖((1 / 2 : 𝕜) • (K₁ - K₂)) * (S.loopShift ((1 / 2 : 𝕜) • (K₁ + K₂))).D‖ < 1)
    (hker : Function.Injective (toEuclideanLin (K₁ - K₂)))
    {f : EuclideanSpace 𝕜 (Fin p) → EuclideanSpace 𝕜 (Fin m)}
    (hf : ∀ ξ, re ⟪f ξ - toEuclideanLin K₂ ξ, f ξ - toEuclideanLin K₁ ξ⟫_𝕜 ≤ 0) :
    S.IsGloballyStable f := by
  obtain ⟨L, hLdef⟩ : ∃ L, L = (1 / 2 : 𝕜) • (K₁ - K₂) := ⟨_, rfl⟩
  have hKL : K₁ - K₂ = (2 : 𝕜) • L := by rw [hLdef]; exact sub_eq_two_smul_half K₁ K₂
  have hKeq : K₁ - L = (1 / 2 : 𝕜) • (K₁ + K₂) := by rw [hLdef]; exact sub_half_smul_sub K₁ K₂
  rw [← hLdef] at hLD
  have hL : Function.Injective (toEuclideanLin L) := by
    intro a b hab
    rw [hLdef, map_smul, LinearMap.smul_apply, LinearMap.smul_apply] at hab
    exact hker ((smul_right_inj (by norm_num : (1 / 2 : 𝕜) ≠ 0)).mp hab)
  obtain ⟨-, hTC, hTO, hball, hTD⟩ :=
    hBRL.ball_subset_stabilizingFeedback_of_isPositiveReal hC hO hKL hL hK₁ hPR
  refine S.isGloballyStable_of_mapOutput hK₁ hL
    (hBRL.isGloballyStable_of_minimal hTC hTO one_pos hball ?_ fun η ↦ ?_)
  · rwa [hTD, hKeq, div_one]
  -- `‖g(η) + LL♯η‖² = Re⟨f(ζ) − K₁ζ, f(ζ) − K₂ζ⟩ + ‖LL♯η‖² ≤ ‖η‖²`.
  change ‖f (toEuclideanLin (sharp L) η) - toEuclideanLin K₁ (toEuclideanLin (sharp L) η) -
    toEuclideanLin (-(L * sharp L)) η‖ ≤ 1 * ‖η‖
  rw [sub_neg_mul_sharp_apply, one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_sq_sub_add_eq hKL]
  nlinarith [hf (toEuclideanLin (sharp L) η),
    pow_le_pow_left₀ (norm_nonneg _) (norm_apply_sharp_apply_le hL η) 2]

/-- Proposition 4.3.2 (b), with the correction from Finding F7: with the assumptions of (a) on
`(A, B, C, D)`, if `p ≥ 1`, `f` is continuous and `Re⟨f(ξ) − K₁ξ, f(ξ) − K₂ξ⟩ < 0` for all
`ξ ≠ 0`, then `(A, B, C, D, f)` is globally asymptotically stable. -/
theorem BoundedRealLemma.isGloballyAsymptoticallyStable_of_isPositiveReal
    (hBRL : BoundedRealLemma) {S : LinearSystem 𝕜 m n p} (hp : p ≠ 0) (hC : S.Controllable)
    (hO : S.Observable) {K₁ K₂ : Matrix (Fin m) (Fin p) 𝕜} (hK₁ : K₁ ∈ admissibleFeedback S.D)
    (hPR : IsPositiveReal fun z ↦ (1 - K₂.map (toComplex 𝕜) * S.complexify.transferFunction z) *
      (1 - K₁.map (toComplex 𝕜) * S.complexify.transferFunction z)⁻¹)
    (hLD : ‖((1 / 2 : 𝕜) • (K₁ - K₂)) * (S.loopShift ((1 / 2 : 𝕜) • (K₁ + K₂))).D‖ < 1)
    {f : EuclideanSpace 𝕜 (Fin p) → EuclideanSpace 𝕜 (Fin m)} (hfc : Continuous f)
    (hf : ∀ ξ, ξ ≠ 0 → re ⟪f ξ - toEuclideanLin K₂ ξ, f ξ - toEuclideanLin K₁ ξ⟫_𝕜 < 0) :
    S.IsGloballyAsymptoticallyStable f := by
  obtain ⟨L, hLdef⟩ : ∃ L, L = (1 / 2 : 𝕜) • (K₁ - K₂) := ⟨_, rfl⟩
  have hKL : K₁ - K₂ = (2 : 𝕜) • L := by rw [hLdef]; exact sub_eq_two_smul_half K₁ K₂
  have hKeq : K₁ - L = (1 / 2 : 𝕜) • (K₁ + K₂) := by rw [hLdef]; exact sub_half_smul_sub K₁ K₂
  rw [← hLdef] at hLD
  -- `L` is injective: if `Lξ = 0`, then `K₂ξ = K₁ξ`, and (4.3.2) would make `‖f(ξ) − K₁ξ‖² < 0`.
  have hL : Function.Injective (toEuclideanLin L) := by
    refine (injective_iff_map_eq_zero _).mpr fun ξ hξ ↦ ?_
    by_contra hne
    have h0 := hf ξ hne
    rw [apply_eq_apply_of_sub_eq_two_smul hKL hξ, inner_self_eq_norm_sq] at h0
    exact absurd h0 (not_lt.mpr (sq_nonneg _))
  -- `f(0) = 0`: `p ≥ 1` gives nonzero vectors arbitrarily close to `0`.
  have hK₁c : Continuous (toEuclideanLin K₁) := LinearMap.continuous_of_finiteDimensional _
  have hK₂c : Continuous (toEuclideanLin K₂) := LinearMap.continuous_of_finiteDimensional _
  have hf0 : f 0 = 0 := by
    obtain ⟨e, he⟩ : ∃ e : EuclideanSpace 𝕜 (Fin p), e ≠ 0 :=
      ⟨_, EuclideanSpace.orthonormal_single.ne_zero ⟨0, Nat.pos_of_ne_zero hp⟩⟩
    have : Nontrivial (EuclideanSpace 𝕜 (Fin p)) := nontrivial_of_ne e 0 he
    have := Module.punctured_nhds_neBot 𝕜 (EuclideanSpace 𝕜 (Fin p)) 0
    have hg : Continuous fun ξ ↦
        re ⟪f ξ - toEuclideanLin K₂ ξ, f ξ - toEuclideanLin K₁ ξ⟫_𝕜 := by
      fun_prop
    have h := le_of_tendsto (hg.continuousWithinAt (s := {0}ᶜ) (x := 0)).tendsto
      (eventually_nhdsWithin_of_forall fun ξ hξ ↦ (hf ξ hξ).le)
    have h2 : ‖f 0‖ ^ 2 ≤ 0 := by simpa [inner_self_eq_norm_sq] using h
    exact norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg (f 0)]) (norm_nonneg _))
  -- `m ≥ 1`, since `L : 𝕜ᵖ → 𝕜ᵐ` is injective.
  have hm : m ≠ 0 := by
    have h := LinearMap.finrank_le_finrank_of_injective hL
    simp only [finrank_euclideanSpace_fin] at h
    omega
  have hsc : Continuous (toEuclideanLin (sharp L)) := LinearMap.continuous_of_finiteDimensional _
  have hgc : Continuous fun η ↦
      f (toEuclideanLin (sharp L) η) - toEuclideanLin K₁ (toEuclideanLin (sharp L) η) := by
    fun_prop
  obtain ⟨-, hTC, hTO, hball, hTD⟩ :=
    hBRL.ball_subset_stabilizingFeedback_of_isPositiveReal hC hO hKL hL hK₁ hPR
  refine S.isGloballyAsymptoticallyStable_of_mapOutput hK₁ hL
    (hBRL.isGloballyAsymptoticallyStable_of_minimal hm hTC hTO one_pos hball hgc ?_
      fun η hη ↦ ?_)
  · rwa [hTD, hKeq, div_one]
  change ‖f (toEuclideanLin (sharp L) η) - toEuclideanLin K₁ (toEuclideanLin (sharp L) η) -
    toEuclideanLin (-(L * sharp L)) η‖ < 1 * ‖η‖
  rw [sub_neg_mul_sharp_apply, one_mul]
  rcases eq_or_ne (toEuclideanLin (sharp L) η) 0 with hζ | hζ
  · -- If `L♯η = 0`, then `g(η) + LL♯η = f(0) = 0`.
    rw [hζ, hf0, map_zero, map_zero, sub_zero, add_zero, norm_zero]
    exact norm_pos_iff.mpr hη
  · rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_sub_add_eq hKL]
    nlinarith [hf _ hζ, pow_le_pow_left₀ (norm_nonneg _) (norm_apply_sharp_apply_le hL η) 2]

/-- Proposition 4.3.2 (c): let `(A, B, C, D)` be controllable and observable, `K₁ ∈ A_C(D)` and
`(I − K₂G)(I − K₁G)⁻¹` positive real. If some `δ > 0` gives
`Re⟨f(ξ) − K₁ξ, f(ξ) − K₂ξ⟩ ≤ −δ‖ξ‖²` for all `ξ`, then `(A, B, C, D, f)` is globally
exponentially stable. -/
theorem BoundedRealLemma.isGloballyExponentiallyStable_of_isPositiveReal
    (hBRL : BoundedRealLemma) {S : LinearSystem 𝕜 m n p} (hC : S.Controllable)
    (hO : S.Observable) {K₁ K₂ : Matrix (Fin m) (Fin p) 𝕜} (hK₁ : K₁ ∈ admissibleFeedback S.D)
    (hPR : IsPositiveReal fun z ↦ (1 - K₂.map (toComplex 𝕜) * S.complexify.transferFunction z) *
      (1 - K₁.map (toComplex 𝕜) * S.complexify.transferFunction z)⁻¹)
    {f : EuclideanSpace 𝕜 (Fin p) → EuclideanSpace 𝕜 (Fin m)}
    (hf : ∃ δ : ℝ, 0 < δ ∧
      ∀ ξ, re ⟪f ξ - toEuclideanLin K₂ ξ, f ξ - toEuclideanLin K₁ ξ⟫_𝕜 ≤ -δ * ‖ξ‖ ^ 2) :
    S.IsGloballyExponentiallyStable f := by
  obtain ⟨δ, hδ, hf⟩ := hf
  obtain ⟨L, hLdef⟩ : ∃ L, L = (1 / 2 : 𝕜) • (K₁ - K₂) := ⟨_, rfl⟩
  have hKL : K₁ - K₂ = (2 : 𝕜) • L := by rw [hLdef]; exact sub_eq_two_smul_half K₁ K₂
  -- `L` is injective: if `Lξ = 0`, then `‖f(ξ) − K₁ξ‖² ≤ −δ‖ξ‖²`, so `ξ = 0`.
  have hL : Function.Injective (toEuclideanLin L) := by
    refine (injective_iff_map_eq_zero _).mpr fun ξ hξ ↦ ?_
    have h0 := hf ξ
    rw [apply_eq_apply_of_sub_eq_two_smul hKL hξ, inner_self_eq_norm_sq] at h0
    have h1 : ‖ξ‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖f ξ - toEuclideanLin K₁ ξ‖]
    exact norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg ξ]) (norm_nonneg _))
  obtain ⟨-, hTC, hTO, hball, -⟩ :=
    hBRL.ball_subset_stabilizingFeedback_of_isPositiveReal hC hO hKL hL hK₁ hPR
  -- Lemma 4.3.1 (c).
  obtain ⟨δ₁, hδ₁, hδ₁1, hδ₁L⟩ := exists_norm_sq_sub_le hL hδ
  refine S.isGloballyExponentiallyStable_of_mapOutput hK₁ hL
    (hBRL.isGloballyExponentiallyStable_of_minimal hTC hTO one_pos hball ⟨δ₁, hδ₁, fun η ↦ ?_⟩)
  change ‖f (toEuclideanLin (sharp L) η) - toEuclideanLin K₁ (toEuclideanLin (sharp L) η) -
    toEuclideanLin (-(L * sharp L)) η‖ ≤ (1 - δ₁) * ‖η‖
  rw [sub_neg_mul_sharp_apply]
  -- With `η₁ := LL♯η ∈ im L`, `L♯η₁ = L♯η`.
  have h1 := hδ₁L _ (LinearMap.mem_range_self (toEuclideanLin L) (toEuclideanLin (sharp L) η))
  rw [toEuclideanLin_sharp_apply hL] at h1
  have hη₁ := pow_le_pow_left₀ (norm_nonneg _) (norm_apply_sharp_apply_le hL η) 2
  have hδ₁' : 0 ≤ 1 - δ₁ := by linarith
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hδ₁' (norm_nonneg _)), norm_sq_sub_add_eq hKL,
    mul_pow]
  nlinarith [hf (toEuclideanLin (sharp L) η), mul_le_mul_of_nonneg_left hη₁ (sq_nonneg (1 - δ₁))]

end LureStability
