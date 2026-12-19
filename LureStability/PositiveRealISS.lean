module

public import LureStability.SectorCondition
public import LureStability.StandardCircleCriterion

/-!
# Proposition 5.4.1 and Corollaries 5.4.2–5.4.3: ISS under positive real assumptions

* Proposition 5.4.1 (p. 76): `BoundedRealLemma.isISS_of_isPositiveReal`.
* Corollary 5.4.2 (p. 78), with the correction from Finding F20:
  `BoundedRealLemma.isISS_of_isPositiveReal_one_sub`.
* Corollary 5.4.3 (p. 78), with the corrections from Finding F18:
  `BoundedRealLemma.isISS_of_sector_of_minimal`.

The proof of Proposition 5.4.1 is that of Proposition 4.3.2 with disturbances. Put
`L := ½(K₁ − K₂)`. A trajectory `(d, x, y)` of `(A, B, C, D, f)` gives the trajectory
`(d, x, Ly)` of `T := (A_{K₁}, B_{K₁}, LC_{K₁}, LD_{K₁})` with `g(η) := f(L♯η) − K₁L♯η`
(`LinearSystem.mem_disturbedBehaviour_mapOutput`). The state and the disturbance are the same, so
ISS of `(T, g)` gives ISS of `(A, B, C, D, f)` (`LinearSystem.isISS_of_mapOutput`). Stage 5.6
gives `B_C(−LL♯, 1) ⊆ S_C(T)`. By (4.3.4) and Lemma 5.1.14, `‖g(η) + LL♯η‖ ≤ ‖η‖ − α₁(‖η‖)`
for some `α₁ ∈ K∞`, so Proposition 5.3.5 applies to `(T, g)`.

Corollary 5.4.2 is the case `K₁ = 0`. Its statement introduces `K ∈ F^{m×p}` but uses `K₂`
(Finding F20); here it is `K`.

Corollary 5.4.3 is the case `K₁ = k₁`, `K₂ = k₂` for a real SISO system. Its proof uses
`|f(ξ) − kξ| ≤ r|ξ| − α(|ξ|)` "as in the proof of Corollary 5.3.4", so it needs the same
corrections (Finding F18): the counterexamples there are controllable and observable. Then
`Re⟨f(ξ) − k₁ξ, f(ξ) − k₂ξ⟩ = |f(ξ) − kξ|² − r²|ξ|² ≤ −r|ξ|α(|ξ|)`. As in Corollary 5.3.4,
`k₁ ≠ d⁻¹` reads `k₁d ≠ 1`, and the quotient is `(1 − k₁g)⁻¹(1 − k₂g)`.
-/

@[expose] public section

open Filter Matrix RCLike Topology
open scoped ComplexOrder ENNReal InnerProductSpace Matrix.Norms.L2Operator NNReal

namespace LureStability

variable {𝕜 : Type*} [RCLike 𝕜] {m n p : ℕ}

namespace LinearSystem

/-- The change of variables in the proof of Proposition 5.4.1: a trajectory `(d, x, y)` of
`(A, B, C, D, f)` gives the trajectory `(d, x, Ly)` of `(A_{K₁}, B_{K₁}, LC_{K₁}, LD_{K₁}, g)`
with `g(η) := f(L♯η) − K₁L♯η`, because `g(Ly) = f(y) − K₁y` and Lemma 3.1.4 applies. -/
theorem mem_disturbedBehaviour_mapOutput (S : LinearSystem 𝕜 m n p)
    {K₁ L : Matrix (Fin m) (Fin p) 𝕜} (hK₁ : K₁ ∈ admissibleFeedback S.D)
    (hL : Function.Injective (toEuclideanLin L))
    {f : EuclideanSpace 𝕜 (Fin p) → EuclideanSpace 𝕜 (Fin m)} {d : ℕ → EuclideanSpace 𝕜 (Fin m)}
    {x : ℕ → EuclideanSpace 𝕜 (Fin n)} {y : ℕ → EuclideanSpace 𝕜 (Fin p)}
    (h : (d, x, y) ∈ S.disturbedBehaviour f) :
    (d, x, fun t ↦ toEuclideanLin L (y t)) ∈
      ((S.loopShift K₁).mapOutput L 0).disturbedBehaviour fun η ↦
        f (toEuclideanLin (sharp L) η) - toEuclideanLin K₁ (toEuclideanLin (sharp L) η) := by
  have h0 : (f ∘ y + d, x, y) ∈ S.behaviour := h
  have h1 := (S.mem_behaviour_loopShift_iff hK₁ (f ∘ y + d) x y).mp h0
  rw [mem_behaviour] at h1
  rw [mem_disturbedBehaviour]
  intro t
  obtain ⟨hx, hy⟩ := h1 t
  simp only [Pi.add_apply, Function.comp_apply] at hx hy
  have hu : f (y t) + d t - toEuclideanLin K₁ (y t) = f (y t) - toEuclideanLin K₁ (y t) + d t := by
    abel
  rw [hu] at hx hy
  simp only [toEuclideanLin_sharp_apply hL, mapOutput_A, mapOutput_B, mapOutput_C, mapOutput_D,
    zero_add, toLpLin_mul_same, LinearMap.comp_apply]
  refine ⟨hx, ?_⟩
  rw [← map_add, ← hy]

/-- In the proof of Proposition 5.4.1, ISS of `(A_{K₁}, B_{K₁}, LC_{K₁}, LD_{K₁}, g)` gives ISS
of `(A, B, C, D, f)`: the two have the same states and disturbances. -/
theorem isISS_of_mapOutput (S : LinearSystem 𝕜 m n p) {K₁ L : Matrix (Fin m) (Fin p) 𝕜}
    (hK₁ : K₁ ∈ admissibleFeedback S.D) (hL : Function.Injective (toEuclideanLin L))
    {f : EuclideanSpace 𝕜 (Fin p) → EuclideanSpace 𝕜 (Fin m)}
    (h : ((S.loopShift K₁).mapOutput L 0).IsISS fun η ↦
      f (toEuclideanLin (sharp L) η) - toEuclideanLin K₁ (toEuclideanLin (sharp L) η)) :
    S.IsISS f := by
  obtain ⟨β, γ, hβ, hγ, h⟩ := h
  exact ⟨β, γ, hβ, hγ, fun d x y hdxy hd ↦
    h d x _ (S.mem_disturbedBehaviour_mapOutput hK₁ hL hdxy) hd⟩

end LinearSystem

/-- Proposition 5.4.1: let `(A, B, C, D)` be controllable and observable, `K₁ ∈ A_C(D)` and
`(I − K₂G)(I − K₁G)⁻¹` positive real. If some `α ∈ K∞` gives
`Re⟨f(ξ) − K₁ξ, f(ξ) − K₂ξ⟩ ≤ −‖ξ‖α(‖ξ‖)` for all `ξ`, then `(A, B, C, D, f)` is ISS. -/
theorem BoundedRealLemma.isISS_of_isPositiveReal (hBRL : BoundedRealLemma)
    {S : LinearSystem 𝕜 m n p} (hC : S.Controllable) (hO : S.Observable)
    {K₁ K₂ : Matrix (Fin m) (Fin p) 𝕜} (hK₁ : K₁ ∈ admissibleFeedback S.D)
    (hPR : IsPositiveReal fun z ↦ (1 - K₂.map (toComplex 𝕜) * S.complexify.transferFunction z) *
      (1 - K₁.map (toComplex 𝕜) * S.complexify.transferFunction z)⁻¹)
    {f : EuclideanSpace 𝕜 (Fin p) → EuclideanSpace 𝕜 (Fin m)}
    (hf : ∃ α : ℝ≥0 → ℝ≥0, IsClassKInf α ∧
      ∀ ξ, re ⟪f ξ - toEuclideanLin K₂ ξ, f ξ - toEuclideanLin K₁ ξ⟫_𝕜 ≤ -(‖ξ‖ * α ‖ξ‖₊)) :
    S.IsISS f := by
  obtain ⟨α, hα, hf⟩ := hf
  obtain ⟨L, hLdef⟩ : ∃ L, L = (1 / 2 : 𝕜) • (K₁ - K₂) := ⟨_, rfl⟩
  have hKL : K₁ - K₂ = (2 : 𝕜) • L := by rw [hLdef]; exact sub_eq_two_smul_half K₁ K₂
  -- `L` is injective: if `Lξ = 0`, then `0 ≤ ‖f(ξ) − K₁ξ‖² ≤ −‖ξ‖α(‖ξ‖)`, so `ξ = 0`.
  have hL : Function.Injective (toEuclideanLin L) := by
    refine (injective_iff_map_eq_zero _).mpr fun ξ hξ ↦ ?_
    by_contra hne
    have h0 := hf ξ
    rw [apply_eq_apply_of_sub_eq_two_smul hKL hξ, inner_self_eq_norm_sq] at h0
    have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hne
    have hα0 : (0 : ℝ) < α ‖ξ‖₊ := by
      have h1 := hα.strictMono (show (0 : ℝ≥0) < ‖ξ‖₊ from nnNorm_pos.mpr hne)
      rw [hα.map_zero] at h1
      exact_mod_cast h1
    nlinarith [sq_nonneg ‖f ξ - toEuclideanLin K₁ ξ‖, mul_pos hpos hα0]
  obtain ⟨-, hTC, hTO, hball, -⟩ :=
    hBRL.ball_subset_stabilizingFeedback_of_isPositiveReal hC hO hKL hL hK₁ hPR
  -- Lemma 5.1.14.
  obtain ⟨α₁, hα₁, hα₁lt, hα₁L⟩ := exists_norm_mul_sharp_sq_sub_le hα hL
  refine S.isISS_of_mapOutput hK₁ hL
    (hBRL.isISS_of_minimal hTC hTO one_pos hball ⟨α₁, hα₁, fun η ↦ ?_⟩)
  change ‖f (toEuclideanLin (sharp L) η) - toEuclideanLin K₁ (toEuclideanLin (sharp L) η) -
    toEuclideanLin (-(L * sharp L)) η‖ ≤ 1 * ‖η‖ - α₁ ‖η‖₊
  have h1 := hα₁L η
  rw [toLpLin_mul_same, LinearMap.comp_apply] at h1
  -- `α₁(‖η‖) ≤ ‖η‖`.
  have hα₁η : (α₁ ‖η‖₊ : ℝ) ≤ ‖η‖ := by
    rcases eq_or_ne η 0 with rfl | hη
    · simp [hα₁.map_zero]
    · exact_mod_cast (hα₁lt _ (nnNorm_pos.mpr hη)).le
  rw [sub_neg_mul_sharp_apply, one_mul, ← sq_le_sq₀ (norm_nonneg _) (sub_nonneg.mpr hα₁η),
    norm_sq_sub_add_eq hKL]
  nlinarith [hf (toEuclideanLin (sharp L) η)]

/-- Corollary 5.4.2, the case `K₁ = 0` of Proposition 5.4.1: let `(A, B, C, D)` be controllable
and observable and `I − KG` positive real. If some `α ∈ K∞` gives
`Re⟨f(ξ), f(ξ) − Kξ⟩ ≤ −‖ξ‖α(‖ξ‖)` for all `ξ`, then `(A, B, C, D, f)` is ISS. The thesis's
statement writes `K₂` for `K` in its hypotheses (Finding F20). -/
theorem BoundedRealLemma.isISS_of_isPositiveReal_one_sub (hBRL : BoundedRealLemma)
    {S : LinearSystem 𝕜 m n p} (hC : S.Controllable) (hO : S.Observable)
    {K : Matrix (Fin m) (Fin p) 𝕜}
    (hPR : IsPositiveReal fun z ↦ 1 - K.map (toComplex 𝕜) * S.complexify.transferFunction z)
    {f : EuclideanSpace 𝕜 (Fin p) → EuclideanSpace 𝕜 (Fin m)}
    (hf : ∃ α : ℝ≥0 → ℝ≥0, IsClassKInf α ∧
      ∀ ξ, re ⟪f ξ - toEuclideanLin K ξ, f ξ⟫_𝕜 ≤ -(‖ξ‖ * α ‖ξ‖₊)) :
    S.IsISS f := by
  refine hBRL.isISS_of_isPositiveReal hC hO (K₁ := 0) (K₂ := K)
    (by simp [mem_admissibleFeedback]) ?_ (by simpa using hf)
  simpa [Matrix.map_zero _ (map_zero (toComplex 𝕜))] using hPR

/-- `1 × 1` matrices commute. -/
theorem mul_comm_fin_one {R : Type*} [CommRing R] (M N : Matrix (Fin 1) (Fin 1) R) :
    M * N = N * M := by
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply, mul_comm]

/-- Corollary 5.4.3, with the corrections from Finding F18: let `(A, b, c, d)` be a real SISO
system that is controllable and observable, with transfer function `g`. Let `k₁ < k₂` with
`k₁d ≠ 1`, and let `(1 − k₂g)/(1 − k₁g)` be positive real. If `f(0) = 0` and some `α ∈ K∞` gives
`k₁ξ² + |ξ|α(|ξ|) ≤ f(ξ)ξ ≤ k₂ξ² − |ξ|α(|ξ|)` for all `ξ`, then `(A, b, c, d, f)` is ISS. Here
`ξ ∈ ℝ¹` has the single entry `ξ 0`, and `‖ξ‖ = |ξ 0|`. -/
theorem BoundedRealLemma.isISS_of_sector_of_minimal (hBRL : BoundedRealLemma) {n : ℕ}
    {S : LinearSystem ℝ 1 n 1} (hC : S.Controllable) (hO : S.Observable) {k₁ k₂ : ℝ}
    (hk : k₁ < k₂) (hk₁ : k₁ * S.D 0 0 ≠ 1)
    (hPR : IsPositiveReal fun z ↦ (1 - (k₁ : ℂ) • S.complexify.transferFunction z)⁻¹ *
      (1 - (k₂ : ℂ) • S.complexify.transferFunction z))
    {f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)} (hf0 : f 0 = 0)
    (hf : ∃ α : ℝ≥0 → ℝ≥0, IsClassKInf α ∧ ∀ ξ : EuclideanSpace ℝ (Fin 1),
      k₁ * ξ 0 ^ 2 + |ξ 0| * α ‖ξ‖₊ ≤ f ξ 0 * ξ 0 ∧
        f ξ 0 * ξ 0 ≤ k₂ * ξ 0 ^ 2 - |ξ 0| * α ‖ξ‖₊) :
    S.IsISS f := by
  obtain ⟨α, hα, hfα⟩ := hf
  have hr : 0 < (k₂ - k₁) / 2 := by linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (c : ℝ) = (k₂ - k₁) / 2 := ⟨⟨(k₂ - k₁) / 2, hr.le⟩, rfl⟩
  have hc0 : 0 < c := by rw [← NNReal.coe_pos, hc]; exact hr
  have hmap (a : ℝ) : (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)).map (toComplex ℝ) = (a : ℂ) • 1 := by
    rw [Matrix.map_smul' _ _ _ (map_mul (toComplex ℝ)),
      Matrix.map_one (toComplex ℝ) (map_zero _) (map_one _), toComplex_real,
      Complex.ofRealHom_eq_coe]
  have hsmul (a : ℝ) (ξ : EuclideanSpace ℝ (Fin 1)) :
      toEuclideanLin (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ξ = a • ξ := by
    simp
  -- Proposition 5.4.1 with `K₁ = k₁I`, `K₂ = k₂I` and `rα` in place of `α`.
  refine hBRL.isISS_of_isPositiveReal hC hO (K₁ := k₁ • 1) (K₂ := k₂ • 1) ?_ ?_
    ⟨fun s ↦ c * α s, (isClassKInf_const_mul hc0).comp hα, fun ξ ↦ ?_⟩
  · -- `k₁I ∈ A(d)`.
    rw [mem_admissibleFeedback, det_fin_one]
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_apply, smul_eq_mul]
    exact sub_ne_zero.mpr hk₁.symm
  · -- The quotient, as `(1 − k₂g)(1 − k₁g)⁻¹`.
    rw [hmap, hmap]
    convert hPR using 2 with z
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul, mul_comm_fin_one]
  · -- `Re⟨f(ξ) − k₁ξ, f(ξ) − k₂ξ⟩ = |f(ξ) − kξ|² − r²|ξ|² ≤ −r|ξ|α(|ξ|)`.
    have hsec := norm_sub_le_of_sector hf0 hα.toIsClassK hfα ξ
    have hB : 0 ≤ (k₂ - k₁) / 2 * ‖ξ‖ - α ‖ξ‖₊ := (norm_nonneg _).trans hsec
    have hKL : k₁ • (1 : Matrix (Fin 1) (Fin 1) ℝ) - k₂ • 1 = (2 : ℝ) • (((k₁ - k₂) / 2) • 1) := by
      rw [smul_smul, ← sub_smul]
      congr 1
      ring
    have hid := norm_sq_sub_add_eq hKL (f ξ) ξ
    have h1 : f ξ - toEuclideanLin (k₁ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ξ +
        toEuclideanLin (((k₁ - k₂) / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ξ =
          f ξ - toEuclideanLin (((k₁ + k₂) / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ξ := by
      rw [hsmul, hsmul, hsmul]
      module
    have h2 : ‖toEuclideanLin (((k₁ - k₂) / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ξ‖ =
        (k₂ - k₁) / 2 * ‖ξ‖ := by
      rw [hsmul, norm_smul, Real.norm_eq_abs, abs_of_neg (show (k₁ - k₂) / 2 < 0 by linarith)]
      ring
    rw [h1, h2] at hid
    simp only [NNReal.coe_mul, hc]
    have hα0 : (0 : ℝ) ≤ α ‖ξ‖₊ := NNReal.coe_nonneg _
    have hαle : (α ‖ξ‖₊ : ℝ) ≤ (k₂ - k₁) / 2 * ‖ξ‖ := by linarith
    nlinarith [mul_le_mul hsec hsec (norm_nonneg _) hB, mul_le_mul_of_nonneg_left hαle hα0]

end LureStability
