module

public import LureStability.Comparison
public import LureStability.Conventions
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Left inverses

Lemmas 4.3.1 (p. 52) and 5.1.14 (p. 66), for a left-invertible `L ∈ F^{m×p}` and the thesis's
`L♯ := (L*L)⁻¹L*`, here `sharp L`.

A matrix has a left inverse exactly when it is injective (`exists_mul_eq_one_iff_injective`). The
statements here assume injectivity, which is how Proposition 4.3.2 (a) states the hypothesis:
`ker(K₁ − K₂) = {0}`.

* Lemma 4.3.1 (a): `toEuclideanLin_mul_sharp`, `LL♯` is the orthogonal projection onto `im L`.
* Lemma 4.3.1 (b): `norm_mul_sharp`, `‖LL♯‖ = 1` when `p ≥ 1`. For `p = 0`, `LL♯ = 0`, and
  `norm_mul_sharp_le` gives `‖LL♯‖ ≤ 1` for every `p`.
* Lemma 4.3.1 (c): `exists_norm_sq_sub_le`. The thesis asks only for `δ₁ > 0`, which `δ₁ = 2`
  satisfies trivially. Its proof gives `δ₁ ∈ (0, 1)`, and so does the statement here.
* Lemma 5.1.14: `exists_norm_mul_sharp_sq_sub_le`, with the thesis's
  `α₁(s) := ¼ (cα(cs/2) ∧ s/2)`.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator NNReal

namespace LureStability

variable {𝕜 : Type*} [RCLike 𝕜] {m p : ℕ}

/-- The thesis's `L♯ := (L*L)⁻¹L*`. It is a left inverse of `L` when `L` is injective
(`sharp_mul`). -/
noncomputable def sharp (L : Matrix (Fin m) (Fin p) 𝕜) : Matrix (Fin p) (Fin m) 𝕜 :=
  (Lᴴ * L)⁻¹ * Lᴴ

variable {L : Matrix (Fin m) (Fin p) 𝕜}

/-- For injective `L`, `L*L` is invertible. -/
theorem isUnit_det_conjTranspose_mul_self (hL : Function.Injective (toEuclideanLin L)) :
    IsUnit (Lᴴ * L).det := by
  rw [← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  refine (injective_iff_map_eq_zero (Lᴴ * L).mulVecLin).2 fun v hv ↦ ?_
  have hLv : L *ᵥ v = 0 := (conjTranspose_mul_self_mulVec_eq_zero L v).1 hv
  have h : toEuclideanLin L (WithLp.toLp 2 v) = toEuclideanLin L 0 := by
    rw [toLpLin_toLp, Matrix.toLin'_apply, hLv, map_zero, WithLp.toLp_zero]
  simpa using congrArg WithLp.ofLp (hL h)

/-- `L♯L = I`: `L♯` is a left inverse of `L`. -/
theorem sharp_mul (hL : Function.Injective (toEuclideanLin L)) : sharp L * L = 1 := by
  rw [sharp, Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_det_conjTranspose_mul_self hL)]

/-- `L*LL♯ = L*`. -/
theorem conjTranspose_mul_mul_sharp (hL : Function.Injective (toEuclideanLin L)) :
    Lᴴ * (L * sharp L) = Lᴴ := by
  rw [sharp, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    mul_nonsing_inv _ (isUnit_det_conjTranspose_mul_self hL), Matrix.one_mul]

/-- `L♯Lz = z`. -/
theorem toEuclideanLin_sharp_apply (hL : Function.Injective (toEuclideanLin L))
    (z : EuclideanSpace 𝕜 (Fin p)) : toEuclideanLin (sharp L) (toEuclideanLin L z) = z := by
  rw [← LinearMap.comp_apply, ← toLpLin_mul_same, sharp_mul hL, toLpLin_one, LinearMap.id_apply]

/-- A matrix has a left inverse if and only if it is injective. -/
theorem exists_mul_eq_one_iff_injective :
    (∃ M : Matrix (Fin p) (Fin m) 𝕜, M * L = 1) ↔ Function.Injective (toEuclideanLin L) := by
  refine ⟨fun ⟨M, hM⟩ ↦ Function.LeftInverse.injective (g := toEuclideanLin M) fun z ↦ ?_,
    fun hL ↦ ⟨sharp L, sharp_mul hL⟩⟩
  rw [← LinearMap.comp_apply, ← toLpLin_mul_same, hM, toLpLin_one, LinearMap.id_apply]

/-- Lemma 4.3.1 (a): `LL♯` is the orthogonal projection onto `im L`. -/
theorem toEuclideanLin_mul_sharp (hL : Function.Injective (toEuclideanLin L))
    (ξ : EuclideanSpace 𝕜 (Fin m)) :
    toEuclideanLin (L * sharp L) ξ = (LinearMap.range (toEuclideanLin L)).starProjection ξ := by
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (K := LinearMap.range (toEuclideanLin L)) ?_ fun _ ⟨z, hz⟩ ↦ ?_).symm
  · rw [toLpLin_mul_same, LinearMap.comp_apply]
    exact LinearMap.mem_range_self _ _
  · have key : toEuclideanLin Lᴴ (ξ - toEuclideanLin (L * sharp L) ξ) = 0 := by
      rw [map_sub, ← LinearMap.comp_apply, ← toLpLin_mul_same, conjTranspose_mul_mul_sharp hL,
        sub_self]
    rw [← hz, ← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint, key,
      inner_zero_left]

/-- `‖LL♯‖ ≤ 1`. -/
theorem norm_mul_sharp_le (hL : Function.Injective (toEuclideanLin L)) : ‖L * sharp L‖ ≤ 1 := by
  refine (l2_opNorm_le_iff _ zero_le_one).2 fun ξ ↦ ?_
  rw [toEuclideanLin_mul_sharp hL, one_mul]
  exact Submodule.norm_starProjection_apply_le _ ξ

/-- Lemma 4.3.1 (b): `‖LL♯‖ = 1` when `p ≥ 1`. -/
theorem norm_mul_sharp (hL : Function.Injective (toEuclideanLin L)) (hp : p ≠ 0) :
    ‖L * sharp L‖ = 1 := by
  refine le_antisymm (norm_mul_sharp_le hL) ?_
  obtain ⟨e, he⟩ : ∃ e : EuclideanSpace 𝕜 (Fin p), e ≠ 0 :=
    ⟨_, EuclideanSpace.orthonormal_single.ne_zero ⟨0, Nat.pos_of_ne_zero hp⟩⟩
  have hLe : toEuclideanLin L e ≠ 0 := fun h ↦ he (hL (h.trans (map_zero _).symm))
  have h := norm_toEuclideanLin_apply_le (L * sharp L) (toEuclideanLin L e)
  rw [toLpLin_mul_same, LinearMap.comp_apply, toEuclideanLin_sharp_apply hL] at h
  exact le_of_mul_le_mul_right (by rwa [one_mul]) (norm_pos_iff.2 hLe)

/-- Lemma 4.3.1 (c): for `δ > 0` there is `δ₁ ∈ (0, 1)` with `‖ξ‖² − δ‖L♯ξ‖² ≤ (1 − δ₁)²‖ξ‖²`
for `ξ ∈ im L`. -/
theorem exists_norm_sq_sub_le (hL : Function.Injective (toEuclideanLin L)) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ < 1 ∧ ∀ ξ ∈ LinearMap.range (toEuclideanLin L),
      ‖ξ‖ ^ 2 - δ * ‖toEuclideanLin (sharp L) ξ‖ ^ 2 ≤ (1 - δ₁) ^ 2 * ‖ξ‖ ^ 2 := by
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = min (δ * ((‖L‖ + 1)⁻¹) ^ 2) (1 / 2) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := hκ ▸ lt_min (by positivity) (by norm_num)
  have hκ1 : κ ≤ 1 / 2 := hκ ▸ min_le_right _ _
  refine ⟨κ / 2, by linarith, by linarith, ?_⟩
  rintro _ ⟨z, rfl⟩
  rw [toEuclideanLin_sharp_apply hL]
  -- On `im L`, `ξ = Lz` and `L♯ξ = z`, so `‖ξ‖ ≤ (‖L‖ + 1)‖L♯ξ‖`.
  have hne : ‖L‖ + 1 ≠ 0 := by positivity
  have h1 : ‖toEuclideanLin L z‖ ^ 2 ≤ (‖L‖ + 1) ^ 2 * ‖z‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_toEuclideanLin_apply_le L z).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg z))) 2
  have h2 : κ * ‖toEuclideanLin L z‖ ^ 2 ≤ δ * ‖z‖ ^ 2 :=
    calc κ * ‖toEuclideanLin L z‖ ^ 2
        ≤ δ * ((‖L‖ + 1)⁻¹) ^ 2 * ((‖L‖ + 1) ^ 2 * ‖z‖ ^ 2) :=
          mul_le_mul (hκ ▸ min_le_left _ _) h1 (sq_nonneg _) (by positivity)
      _ = δ * ‖z‖ ^ 2 := by rw [inv_pow, mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero 2 hne)]
  nlinarith [mul_nonneg (sq_nonneg κ) (sq_nonneg ‖toEuclideanLin L z‖)]

/-- Lemma 5.1.14 (p. 66): for `α ∈ K∞` and injective `L`, there is `α₁ ∈ K∞` with `α₁ < id` on
`(0, ∞)` and `‖LL♯ξ‖² − ‖L♯ξ‖ α(‖L♯ξ‖) ≤ (‖ξ‖ − α₁(‖ξ‖))²` for every `ξ`. -/
theorem exists_norm_mul_sharp_sq_sub_le {α : ℝ≥0 → ℝ≥0} (hα : IsClassKInf α)
    (hL : Function.Injective (toEuclideanLin L)) :
    ∃ α₁ : ℝ≥0 → ℝ≥0, IsClassKInf α₁ ∧ (∀ s, 0 < s → α₁ s < s) ∧
      ∀ ξ : EuclideanSpace 𝕜 (Fin m),
        ‖toEuclideanLin (L * sharp L) ξ‖ ^ 2 -
            ‖toEuclideanLin (sharp L) ξ‖ * α ‖toEuclideanLin (sharp L) ξ‖₊ ≤
          (‖ξ‖ - α₁ ‖ξ‖₊) ^ 2 := by
  -- `c‖LL♯ξ‖ ≤ ‖L♯ξ‖` with `c := 1/(‖L‖ + 1)`, because `LL♯ξ = L(L♯ξ)`.
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, c = (‖L‖₊ + 1)⁻¹ := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hcL (ξ : EuclideanSpace 𝕜 (Fin m)) :
      c * ‖toEuclideanLin (L * sharp L) ξ‖₊ ≤ ‖toEuclideanLin (sharp L) ξ‖₊ := by
    rw [hc, inv_mul_le_iff₀ (by positivity), toLpLin_mul_same, LinearMap.comp_apply,
      ← NNReal.coe_le_coe]
    push_cast
    exact (norm_toEuclideanLin_apply_le L _).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  -- The thesis's `α₁(s) := ¼ (cα(cs/2) ∧ s/2)`.
  have hK : IsClassKInf fun s ↦ min (c * α (c * s / 2)) (s / 2) / 2 / 2 :=
    isClassKInf_div_two.comp (isClassKInf_div_two.comp
      (((isClassKInf_const_mul hc0).comp (hα.comp (isClassKInf_div_two.comp
        (isClassKInf_const_mul hc0)))).min isClassKInf_div_two))
  refine ⟨fun s ↦ min (c * α (c * s / 2)) (s / 2) / 2 / 2, hK, fun s hs ↦ ?_, fun ξ ↦ ?_⟩
  · calc min (c * α (c * s / 2)) (s / 2) / 2 / 2 ≤ s / 2 / 2 / 2 := by
          gcongr
          exact min_le_right _ _
      _ < s := by
          rw [← NNReal.coe_lt_coe]
          push_cast
          linarith [NNReal.coe_pos.2 hs]
  beta_reduce
  -- Split `ξ = ξ₁ + ξ₂` along `im L`, so that `ξ₁ = LL♯ξ`.
  obtain ⟨ξ₁, hξ₁⟩ : ∃ v, v = (LinearMap.range (toEuclideanLin L)).starProjection ξ := ⟨_, rfl⟩
  obtain ⟨ξ₂, hξ₂⟩ : ∃ v, v = (LinearMap.range (toEuclideanLin L))ᗮ.starProjection ξ :=
    ⟨_, rfl⟩
  have hP : toEuclideanLin (L * sharp L) ξ = ξ₁ := by
    rw [hξ₁]
    exact toEuclideanLin_mul_sharp hL ξ
  have hpyth : ‖ξ‖ ^ 2 = ‖ξ₁‖ ^ 2 + ‖ξ₂‖ ^ 2 := by
    rw [hξ₁, hξ₂]
    exact Submodule.norm_sq_eq_add_norm_sq_starProjection ξ _
  have htri : ‖ξ‖₊ ≤ ‖ξ₁‖₊ + ‖ξ₂‖₊ := by
    have h := Submodule.starProjection_add_starProjection_orthogonal
      (K := LinearMap.range (toEuclideanLin L)) ξ
    rw [← hξ₁, ← hξ₂] at h
    rw [← h]
    exact nnNorm_add_le ξ₁ ξ₂
  have hct : c * ‖ξ₁‖₊ ≤ ‖toEuclideanLin (sharp L) ξ‖₊ := by
    rw [← hP]
    exact hcL ξ
  have hmono : (c : ℝ) * ‖ξ₁‖ * α (c * ‖ξ₁‖₊) ≤
      ‖toEuclideanLin (sharp L) ξ‖ * α ‖toEuclideanLin (sharp L) ξ‖₊ := by
    exact_mod_cast mul_le_mul hct (hα.strictMono.monotone hct) zero_le zero_le
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, a = min (c * α (c * ‖ξ‖₊ / 2)) (‖ξ‖₊ / 2) / 2 / 2 := ⟨_, rfl⟩
  rw [← ha, hP]
  -- `2‖ξ‖α₁(‖ξ‖) ≤ ‖ξ₂‖² + c‖ξ₁‖α(c‖ξ₁‖)`, by cases on the larger of `‖ξ₁‖` and `‖ξ₂‖`.
  have h2Na : 2 * ‖ξ‖ * a ≤ ‖ξ₂‖ ^ 2 + c * ‖ξ₁‖ * α (c * ‖ξ₁‖₊) := by
    have hnn : (0 : ℝ) ≤ c * ‖ξ₁‖ * α (c * ‖ξ₁‖₊) := by positivity
    rcases le_total ‖ξ₂‖₊ ‖ξ₁‖₊ with h | h
    · have hN : ‖ξ‖₊ ≤ 2 * ‖ξ₁‖₊ := htri.trans (by rw [two_mul]; exact add_le_add le_rfl h)
      have hcN : c * ‖ξ‖₊ / 2 ≤ c * ‖ξ₁‖₊ := by
        rw [div_le_iff₀ two_pos]
        calc c * ‖ξ‖₊ ≤ c * (2 * ‖ξ₁‖₊) := mul_le_mul_of_nonneg_left hN zero_le
          _ = c * ‖ξ₁‖₊ * 2 := by ring
      have ha' : a ≤ c * α (c * ‖ξ₁‖₊) / 2 / 2 := by
        rw [ha]
        gcongr
        exact (min_le_left _ _).trans
          (mul_le_mul_of_nonneg_left (hα.strictMono.monotone hcN) zero_le)
      have hN' : ‖ξ‖ ≤ 2 * ‖ξ₁‖ := by exact_mod_cast hN
      have ha'' : (a : ℝ) ≤ c * α (c * ‖ξ₁‖₊) / 2 / 2 := by exact_mod_cast ha'
      nlinarith [mul_le_mul hN' ha'' a.coe_nonneg (by positivity : (0 : ℝ) ≤ 2 * ‖ξ₁‖)]
    · have hN : ‖ξ‖₊ ≤ 2 * ‖ξ₂‖₊ := htri.trans (by rw [two_mul]; exact add_le_add h le_rfl)
      have ha' : a ≤ ‖ξ‖₊ / 2 / 2 / 2 := by
        rw [ha]
        gcongr
        exact min_le_right _ _
      have hN' : ‖ξ‖ ≤ 2 * ‖ξ₂‖ := by exact_mod_cast hN
      have ha'' : (a : ℝ) ≤ ‖ξ‖ / 2 / 2 / 2 := by exact_mod_cast ha'
      nlinarith [mul_le_mul_of_nonneg_left ha'' (norm_nonneg ξ),
        mul_self_le_mul_self (norm_nonneg ξ) hN']
  nlinarith [sq_nonneg (a : ℝ)]

end LureStability
