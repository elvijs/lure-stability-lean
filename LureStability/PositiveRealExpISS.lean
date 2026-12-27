module

public import LureStability.ExponentialWeighting
public import LureStability.PositiveRealISS

/-!
# Corollary 5.5.5: exponential ISS under positive real assumptions

* Corollary 5.5.5 (p. 82): `BoundedRealLemma.isExpISS_of_isPositiveReal`.

The thesis omits the proof, as "it is similar to the proof of Proposition 5.4.1", and gives its
key step (5.5.6). Put `L := ½(K₁ − K₂)`, `T := (A_{K₁}, B_{K₁}, LC_{K₁}, LD_{K₁})` and
`g(η) := f(L♯η) − K₁L♯η`, as in Proposition 5.4.1. The proof is that of Proposition 4.3.2 (c),
with disturbances and with Proposition 5.5.3 in place of Proposition 4.2.9:

* `L` is injective, and `B_C(−LL♯, 1) ⊆ S_C(T)`. This is the ball condition of Proposition 4.3.2
  for stabilizable and detectable systems. Positive realness gives `K := K₁ − L ∈ A_C(D)` and
  `‖LG^K‖_H∞ ≤ 1`. The system `(A_K, B_K, LC_K, LD_K)` is stabilizable and detectable, by
  Lemma 3.1.4 (c) and `LinearSystem.Detectable.mapOutput`. So Lemma 3.2.2 makes `A_K` Schur stable
  (`BoundedRealLemma.schurStable_of_ne_top`), and Lemma 3.2.7 gives the ball condition.
* (5.5.6): Lemma 4.3.1 (c) at `LL♯η ∈ im L` and `‖LL♯η‖ ≤ ‖η‖` give `δ₁ ∈ (0, 1)` with
  `‖LL♯η‖² − δ‖L♯η‖² ≤ (1 − δ₁)²‖η‖²`. With (4.3.4) this gives `‖g(η) + LL♯η‖ ≤ (1 − δ₁)‖η‖`,
  so Proposition 5.5.3 makes `(T, g)` exponentially ISS.
* `(A, B, C, D, f)` and `(T, g)` have the same states and disturbances
  (`LinearSystem.mem_disturbedBehaviour_mapOutput`), so `(A, B, C, D, f)` is exponentially ISS
  (`LinearSystem.isExpISS_of_mapOutput`).

The thesis states (5.5.6) "for any `δ ≥ 0`". It needs `δ > 0`, which Corollary 5.5.5 assumes
(Finding F21). As in Proposition 4.3.2, the thesis's `⟨f(ξ) − K₁ξ, f(ξ) − K₂ξ⟩` is Lean's
`⟪f ξ − K₂ξ, f ξ − K₁ξ⟫`, and positive realness is read pointwise.
-/

@[expose] public section

open Filter Matrix RCLike Topology
open scoped ComplexOrder ENNReal InnerProductSpace Matrix.Norms.L2Operator NNReal

namespace LureStability

variable {𝕜 : Type*} [RCLike 𝕜] {m n p : ℕ}

namespace LinearSystem

/-- `(A, B, XC, Y + XD)` is stabilizable if `(A, B, C, D)` is: `A` and `B` are unchanged. -/
theorem Stabilizable.mapOutput {T : LinearSystem 𝕜 m n p} (h : T.Stabilizable) {q : ℕ}
    (X : Matrix (Fin q) (Fin p) 𝕜) (Y : Matrix (Fin q) (Fin m) 𝕜) :
    (T.mapOutput X Y).Stabilizable :=
  h

/-- `(A, B, XC, Y + XD)` is detectable if `(A, B, C, D)` is and `X` is injective: if `A + HC` is
Schur stable, then so is `A + (HX♯)(XC) = A + HC`. -/
theorem Detectable.mapOutput {T : LinearSystem 𝕜 m n p} (h : T.Detectable) {q : ℕ}
    {X : Matrix (Fin q) (Fin p) 𝕜} (hX : Function.Injective (toEuclideanLin X))
    (Y : Matrix (Fin q) (Fin m) 𝕜) : (T.mapOutput X Y).Detectable := by
  obtain ⟨H, hH⟩ := detectable_iff.mp h
  refine detectable_iff.mpr ⟨H * sharp X, ?_⟩
  rwa [mapOutput_A, mapOutput_C, Matrix.mul_assoc, ← Matrix.mul_assoc (sharp X), sharp_mul hX,
    Matrix.one_mul]

/-- In the proof of Corollary 5.5.5, exponential ISS of `(A_{K₁}, B_{K₁}, LC_{K₁}, LD_{K₁}, g)`
gives exponential ISS of `(A, B, C, D, f)`: the two have the same states and disturbances. -/
theorem isExpISS_of_mapOutput (S : LinearSystem 𝕜 m n p) {K₁ L : Matrix (Fin m) (Fin p) 𝕜}
    (hK₁ : K₁ ∈ admissibleFeedback S.D) (hL : Function.Injective (toEuclideanLin L))
    {f : EuclideanSpace 𝕜 (Fin p) → EuclideanSpace 𝕜 (Fin m)}
    (h : ((S.loopShift K₁).mapOutput L 0).IsExpISS fun η ↦
      f (toEuclideanLin (sharp L) η) - toEuclideanLin K₁ (toEuclideanLin (sharp L) η)) :
    S.IsExpISS f := by
  obtain ⟨c₁, c₂, hc₁, hc₂, a, ha, h⟩ := h
  exact ⟨c₁, c₂, hc₁, hc₂, a, ha, fun d x y hdxy hd ↦
    h d x _ (S.mem_disturbedBehaviour_mapOutput hK₁ hL hdxy) hd⟩

end LinearSystem

/-- Corollary 5.5.5: let `(A, B, C, D)` be stabilizable and detectable, `K₁ ∈ A_C(D)` and
`(I − K₂G)(I − K₁G)⁻¹` positive real. If some `δ > 0` gives
`Re⟨f(ξ) − K₁ξ, f(ξ) − K₂ξ⟩ ≤ −δ‖ξ‖²` for all `ξ`, then `(A, B, C, D, f)` is exponentially
ISS. -/
theorem BoundedRealLemma.isExpISS_of_isPositiveReal (hBRL : BoundedRealLemma)
    {S : LinearSystem 𝕜 m n p} (hS : S.Stabilizable) (hD : S.Detectable)
    {K₁ K₂ : Matrix (Fin m) (Fin p) 𝕜} (hK₁ : K₁ ∈ admissibleFeedback S.D)
    (hPR : IsPositiveReal fun z ↦ (1 - K₂.map (toComplex 𝕜) * S.complexify.transferFunction z) *
      (1 - K₁.map (toComplex 𝕜) * S.complexify.transferFunction z)⁻¹)
    {f : EuclideanSpace 𝕜 (Fin p) → EuclideanSpace 𝕜 (Fin m)}
    (hf : ∃ δ : ℝ, 0 < δ ∧
      ∀ ξ, re ⟪f ξ - toEuclideanLin K₂ ξ, f ξ - toEuclideanLin K₁ ξ⟫_𝕜 ≤ -δ * ‖ξ‖ ^ 2) :
    S.IsExpISS f := by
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
  -- `K := K₁ − L ∈ A_C(D)` and `‖LG^K‖_H∞ ≤ 1`. By Lemma 3.2.2 for the stabilizable and
  -- detectable `(A_K, B_K, LC_K, LD_K)`, `A_K` is Schur stable.
  obtain ⟨hK, hG⟩ := S.hInfNorm_mapOutput_loopShift_le_one_of_isPositiveReal hKL hK₁ hPR
  have hA := hBRL.schurStable_of_ne_top _
    (((S.stabilizable_loopShift_iff hK).mpr hS).mapOutput L 0)
    (((S.detectable_loopShift_iff hK).mpr hD).mapOutput hL 0)
    (ne_top_of_le_ne_top ENNReal.one_ne_top hG)
  obtain ⟨hball, -⟩ := S.ball_subset_stabilizingFeedback_mapOutput hL hK₁ hK hA hG
  -- Lemma 4.3.1 (c).
  obtain ⟨δ₁, hδ₁, hδ₁1, hδ₁L⟩ := exists_norm_sq_sub_le hL hδ
  refine S.isExpISS_of_mapOutput hK₁ hL (hBRL.isExpISS one_pos hball ⟨δ₁, hδ₁, fun η ↦ ?_⟩)
  change ‖f (toEuclideanLin (sharp L) η) - toEuclideanLin K₁ (toEuclideanLin (sharp L) η) -
    toEuclideanLin (-(L * sharp L)) η‖ ≤ (1 - δ₁) * ‖η‖
  rw [sub_neg_mul_sharp_apply]
  -- (5.5.6): with `η₁ := LL♯η ∈ im L`, `L♯η₁ = L♯η`.
  have h1 := hδ₁L _ (LinearMap.mem_range_self (toEuclideanLin L) (toEuclideanLin (sharp L) η))
  rw [toEuclideanLin_sharp_apply hL] at h1
  have hη₁ := pow_le_pow_left₀ (norm_nonneg _) (norm_apply_sharp_apply_le hL η) 2
  have hδ₁' : 0 ≤ 1 - δ₁ := by linarith
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hδ₁' (norm_nonneg _)), norm_sq_sub_add_eq hKL,
    mul_pow]
  nlinarith [hf (toEuclideanLin (sharp L) η), mul_le_mul_of_nonneg_left hη₁ (sq_nonneg (1 - δ₁))]

end LureStability
