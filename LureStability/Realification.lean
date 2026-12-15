module

public import LureStability.Controllability

/-!
# Realification of complex systems

A complex system `T = (A, B, C, D) ∈ Σ(m, n, p; ℂ)` acts on `ℂⁿ ≅ ℝⁿ × ℝⁿ`, so it is also a real
system `T_ℝ ∈ Σ(2m, 2n, 2p; ℝ)`, its realification (`LinearSystem.realify`). Each matrix
`M = M₁ + iM₂` becomes `[[M₁, −M₂], [M₂, M₁]]` (`realify`), with real parts first.

Over `ℂ`, the realification of `M` maps `(a, −ia)` to `(Ma, −iMa)` and `(b, ib)` to `(M̄b, iM̄b)`,
where `M̄b` is the conjugate of `Mb̄` (`realify_map_mulVec_embPlus`,
`realify_map_mulVec_embMinus`). Every vector of `ℂ^{2k}` is the sum of one vector of each kind,
and `‖(a, −ia) + (b, ib)‖² = 2‖a‖² + 2‖b‖²`. This gives:

* `T_ℝ` is observable when `T` is (`LinearSystem.Observable.realify`). A real vector of `ℝ^{2n}`,
  doubled, is `(a, −ia) + (ā, iā)`, so `CₙAₙᵏ` annihilates it only if `CAᵏa = 0`.
* `T_ℝ` is controllable when `T` is (`LinearSystem.Controllable.realify`), by duality: the
  realification of `M*` is the transpose of the realification of `M`.
* At `z` with `|z| > 1`, the transfer function of `T_ℝ` acts as `G(z)` on the first kind of vector
  and as the conjugate of `G(z̄)` on the second, so `‖G‖_H∞ ≤ 1` passes to `T_ℝ`
  (`LinearSystem.hInfNorm_realify_le_one`). Where `zI − Aₙ` is singular, Lean's transfer function
  is `Dₙ`, and then `zI − A` or `z̄I − A` is singular too, so `‖D‖ ≤ 1`.
-/

@[expose] public section

open Matrix Complex
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace LureStability

variable {k m n p : ℕ}

/-- The embedding of `ℝ` in `ℂ` is the coercion. -/
theorem toComplex_real_apply (x : ℝ) : toComplex ℝ x = x := by
  rw [toComplex_real]
  rfl

/-- The realification `[[Re M, −Im M], [Im M, Re M]] ∈ ℝ^{2p×2m}` of `M ∈ ℂ^{p×m}`: the matrix of
`M` acting on `ℂ^m ≅ ℝ^m × ℝ^m`, with real parts first. -/
def realify (M : Matrix (Fin p) (Fin m) ℂ) : Matrix (Fin (p + p)) (Fin (m + m)) ℝ :=
  reindex finSumFinEquiv finSumFinEquiv
    (fromBlocks (M.map Complex.re) (-M.map Complex.im) (M.map Complex.im) (M.map Complex.re))

@[simp] theorem realify_apply_castAdd_castAdd (M : Matrix (Fin p) (Fin m) ℂ) (a : Fin p)
    (b : Fin m) : realify M (Fin.castAdd p a) (Fin.castAdd m b) = (M a b).re := by
  simp only [realify, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
    fromBlocks_apply₁₁, Matrix.map_apply]

@[simp] theorem realify_apply_castAdd_natAdd (M : Matrix (Fin p) (Fin m) ℂ) (a : Fin p)
    (b : Fin m) : realify M (Fin.castAdd p a) (Fin.natAdd m b) = -(M a b).im := by
  simp only [realify, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₁₂, Matrix.neg_apply, Matrix.map_apply]

@[simp] theorem realify_apply_natAdd_castAdd (M : Matrix (Fin p) (Fin m) ℂ) (a : Fin p)
    (b : Fin m) : realify M (Fin.natAdd p a) (Fin.castAdd m b) = (M a b).im := by
  simp only [realify, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₂₁, Matrix.map_apply]

@[simp] theorem realify_apply_natAdd_natAdd (M : Matrix (Fin p) (Fin m) ℂ) (a : Fin p)
    (b : Fin m) : realify M (Fin.natAdd p a) (Fin.natAdd m b) = (M a b).re := by
  simp only [realify, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_natAdd,
    fromBlocks_apply₂₂, Matrix.map_apply]

/-- The realification of `M*` is the transpose of the realification of `M`. -/
theorem realify_conjTranspose (M : Matrix (Fin p) (Fin m) ℂ) : realify Mᴴ = (realify M)ᴴ := by
  ext i j
  refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) i
  · refine Fin.addCases (fun b ↦ ?_) (fun b ↦ ?_) j
    · simp only [realify_apply_castAdd_castAdd, conjTranspose_apply, star_trivial,
        Complex.star_def, Complex.conj_re]
    · simp only [realify_apply_castAdd_natAdd, realify_apply_natAdd_castAdd, conjTranspose_apply,
        star_trivial, Complex.star_def, Complex.conj_im, neg_neg]
  · refine Fin.addCases (fun b ↦ ?_) (fun b ↦ ?_) j
    · simp only [realify_apply_natAdd_castAdd, realify_apply_castAdd_natAdd, conjTranspose_apply,
        star_trivial, Complex.star_def, Complex.conj_im]
    · simp only [realify_apply_natAdd_natAdd, conjTranspose_apply, star_trivial,
        Complex.star_def, Complex.conj_re]

/-- `x ↦ (x, −ix) ∈ ℂ^{2k}`. -/
def embPlus (x : Fin k → ℂ) : Fin (k + k) → ℂ :=
  Fin.append x fun j ↦ -I * x j

/-- `x ↦ (x, ix) ∈ ℂ^{2k}`. -/
def embMinus (x : Fin k → ℂ) : Fin (k + k) → ℂ :=
  Fin.append x fun j ↦ I * x j

@[simp] theorem embPlus_castAdd (x : Fin k → ℂ) (j : Fin k) :
    embPlus x (Fin.castAdd k j) = x j :=
  Fin.append_left _ _ _

@[simp] theorem embPlus_natAdd (x : Fin k → ℂ) (j : Fin k) :
    embPlus x (Fin.natAdd k j) = -I * x j :=
  Fin.append_right _ _ _

@[simp] theorem embMinus_castAdd (x : Fin k → ℂ) (j : Fin k) :
    embMinus x (Fin.castAdd k j) = x j :=
  Fin.append_left _ _ _

@[simp] theorem embMinus_natAdd (x : Fin k → ℂ) (j : Fin k) :
    embMinus x (Fin.natAdd k j) = I * x j :=
  Fin.append_right _ _ _

@[simp] theorem embPlus_zero : embPlus (0 : Fin k → ℂ) = 0 := by
  funext i
  refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) i
  · simp only [embPlus_castAdd, Pi.zero_apply]
  · simp only [embPlus_natAdd, Pi.zero_apply, mul_zero]

@[simp] theorem embMinus_zero : embMinus (0 : Fin k → ℂ) = 0 := by
  funext i
  refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) i
  · simp only [embMinus_castAdd, Pi.zero_apply]
  · simp only [embMinus_natAdd, Pi.zero_apply, mul_zero]

theorem embPlus_add (x y : Fin k → ℂ) : embPlus (x + y) = embPlus x + embPlus y := by
  funext i
  refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) i
  · simp only [embPlus_castAdd, Pi.add_apply]
  · simp only [embPlus_natAdd, Pi.add_apply, mul_add]

theorem embMinus_add (x y : Fin k → ℂ) : embMinus (x + y) = embMinus x + embMinus y := by
  funext i
  refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) i
  · simp only [embMinus_castAdd, Pi.add_apply]
  · simp only [embMinus_natAdd, Pi.add_apply, mul_add]

theorem embPlus_sub (x y : Fin k → ℂ) : embPlus (x - y) = embPlus x - embPlus y := by
  funext i
  refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) i
  · simp only [embPlus_castAdd, Pi.sub_apply]
  · simp only [embPlus_natAdd, Pi.sub_apply, mul_sub]

theorem embMinus_sub (x y : Fin k → ℂ) : embMinus (x - y) = embMinus x - embMinus y := by
  funext i
  refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) i
  · simp only [embMinus_castAdd, Pi.sub_apply]
  · simp only [embMinus_natAdd, Pi.sub_apply, mul_sub]

theorem embPlus_smul (c : ℂ) (x : Fin k → ℂ) : embPlus (c • x) = c • embPlus x := by
  funext i
  refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) i
  · simp only [embPlus_castAdd, Pi.smul_apply]
  · simp only [embPlus_natAdd, Pi.smul_apply, smul_eq_mul]
    ring

theorem embMinus_smul (c : ℂ) (x : Fin k → ℂ) : embMinus (c • x) = c • embMinus x := by
  funext i
  refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) i
  · simp only [embMinus_castAdd, Pi.smul_apply]
  · simp only [embMinus_natAdd, Pi.smul_apply, smul_eq_mul]
    ring

/-- Every vector of `ℂ^{2k}` is `(a, −ia) + (b, ib)` for some `a` and `b`. -/
theorem exists_embPlus_add_embMinus (w : Fin (k + k) → ℂ) :
    ∃ a b : Fin k → ℂ, embPlus a + embMinus b = w := by
  refine ⟨fun j ↦ (w (Fin.castAdd k j) + I * w (Fin.natAdd k j)) / 2,
    fun j ↦ (w (Fin.castAdd k j) - I * w (Fin.natAdd k j)) / 2, ?_⟩
  funext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · simp only [Pi.add_apply, embPlus_castAdd, embMinus_castAdd]
    ring
  · simp only [Pi.add_apply, embPlus_natAdd, embMinus_natAdd]
    linear_combination (-w (Fin.natAdd k j)) * I_sq

/-- `(x, −ix) + (y, iy) = 0` only for `x = y = 0`. -/
theorem embPlus_add_embMinus_eq_zero {x y : Fin k → ℂ} (h : embPlus x + embMinus y = 0) :
    x = 0 ∧ y = 0 := by
  have h1 (j : Fin k) := congrFun h (Fin.castAdd k j)
  have h2 (j : Fin k) := congrFun h (Fin.natAdd k j)
  simp only [Pi.add_apply, embPlus_castAdd, embMinus_castAdd, embPlus_natAdd, embMinus_natAdd,
    Pi.zero_apply] at h1 h2
  constructor
  · funext j
    rw [Pi.zero_apply]
    linear_combination (1 / 2 : ℂ) * h1 j + (I / 2) * h2 j + ((x j - y j) / 2) * I_sq
  · funext j
    rw [Pi.zero_apply]
    linear_combination (1 / 2 : ℂ) * h1 j - (I / 2) * h2 j + ((y j - x j) / 2) * I_sq

/-- A real vector of `ℝ^{2k}`, doubled and viewed in `ℂ^{2k}`, is `(a, −ia) + (ā, iā)`. -/
theorem exists_embPlus_add_embMinus_star (ξ : Fin (k + k) → ℝ) :
    ∃ a : Fin k → ℂ, embPlus a + embMinus (star a) = (2 : ℂ) • (toComplex ℝ ∘ ξ) := by
  refine ⟨fun j ↦ ξ (Fin.castAdd k j) + I * ξ (Fin.natAdd k j), ?_⟩
  funext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · simp only [Pi.add_apply, Pi.star_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul,
      embPlus_castAdd, embMinus_castAdd, toComplex_real_apply, Complex.star_def, map_add,
      map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  · simp only [Pi.add_apply, Pi.star_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul,
      embPlus_natAdd, embMinus_natAdd, toComplex_real_apply, Complex.star_def, map_add,
      map_mul, Complex.conj_ofReal, Complex.conj_I]
    linear_combination (-2 * (ξ (Fin.natAdd k j) : ℂ)) * I_sq

theorem star_eq_re_sub_im (z : ℂ) : star z = z.re - z.im * I := by
  rw [Complex.star_def]
  apply Complex.ext <;> simp

/-- The complexified realification of `M` maps `(x, −ix)` to `(Mx, −iMx)`. -/
theorem realify_map_mulVec_embPlus (M : Matrix (Fin p) (Fin m) ℂ) (x : Fin m → ℂ) :
    (realify M).map (toComplex ℝ) *ᵥ embPlus x = embPlus (M *ᵥ x) := by
  funext i
  refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) i
  · simp only [mulVec, dotProduct, Fin.sum_univ_add, Matrix.map_apply,
      realify_apply_castAdd_castAdd, realify_apply_castAdd_natAdd, embPlus_castAdd,
      embPlus_natAdd, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [toComplex_real_apply, toComplex_real_apply, Complex.ofReal_neg]
    linear_combination (x b) * Complex.re_add_im (M a b)
  · simp only [mulVec, dotProduct, Fin.sum_univ_add, Matrix.map_apply,
      realify_apply_natAdd_castAdd, realify_apply_natAdd_natAdd, embPlus_castAdd,
      embPlus_natAdd, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [toComplex_real_apply, toComplex_real_apply]
    linear_combination (-I * x b) * Complex.re_add_im (M a b) + ((M a b).im * x b) * I_sq

/-- The complexified realification of `M` maps `(x, ix)` to `(y, iy)` with `y` the conjugate of
`Mx̄`. -/
theorem realify_map_mulVec_embMinus (M : Matrix (Fin p) (Fin m) ℂ) (x : Fin m → ℂ) :
    (realify M).map (toComplex ℝ) *ᵥ embMinus x = embMinus (star (M *ᵥ star x)) := by
  funext i
  refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) i
  · simp only [mulVec, dotProduct, Fin.sum_univ_add, Matrix.map_apply,
      realify_apply_castAdd_castAdd, realify_apply_castAdd_natAdd, embMinus_castAdd,
      embMinus_natAdd, Pi.star_apply, star_sum, star_mul', star_star, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [toComplex_real_apply, toComplex_real_apply, Complex.ofReal_neg, star_eq_re_sub_im]
    ring
  · simp only [mulVec, dotProduct, Fin.sum_univ_add, Matrix.map_apply,
      realify_apply_natAdd_castAdd, realify_apply_natAdd_natAdd, embMinus_castAdd,
      embMinus_natAdd, Pi.star_apply, star_sum, star_mul', star_star, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [toComplex_real_apply, toComplex_real_apply, star_eq_re_sub_im]
    linear_combination ((M a b).im * x b) * I_sq

theorem realify_map_pow_mulVec_embPlus (A : Matrix (Fin n) (Fin n) ℂ) (t : ℕ) (x : Fin n → ℂ) :
    ((realify A).map (toComplex ℝ)) ^ t *ᵥ embPlus x = embPlus (A ^ t *ᵥ x) := by
  induction t generalizing x with
  | zero => simp only [pow_zero, one_mulVec]
  | succ t ih =>
    rw [pow_succ ((realify A).map (toComplex ℝ)), ← mulVec_mulVec, realify_map_mulVec_embPlus, ih,
      mulVec_mulVec, ← pow_succ]

theorem realify_map_pow_mulVec_embMinus (A : Matrix (Fin n) (Fin n) ℂ) (t : ℕ) (x : Fin n → ℂ) :
    ((realify A).map (toComplex ℝ)) ^ t *ᵥ embMinus x = embMinus (star (A ^ t *ᵥ star x)) := by
  induction t generalizing x with
  | zero => simp only [pow_zero, one_mulVec, star_star]
  | succ t ih =>
    rw [pow_succ ((realify A).map (toComplex ℝ)), ← mulVec_mulVec, realify_map_mulVec_embMinus,
      ih, star_star, mulVec_mulVec, ← pow_succ]

/-- `‖(a, −ia) + (b, ib)‖² = 2‖a‖² + 2‖b‖²`. -/
theorem norm_sq_embPlus_add_embMinus (a b : Fin k → ℂ) :
    ‖(WithLp.toLp 2 (embPlus a + embMinus b) : EuclideanSpace ℂ (Fin (k + k)))‖ ^ 2 =
      2 * ‖(WithLp.toLp 2 a : EuclideanSpace ℂ (Fin k))‖ ^ 2 +
        2 * ‖(WithLp.toLp 2 b : EuclideanSpace ℂ (Fin k))‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_add, Pi.add_apply,
    embPlus_castAdd, embMinus_castAdd, embPlus_natAdd, embMinus_natAdd, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
  ring

theorem norm_toLp_star (v : Fin k → ℂ) :
    ‖(WithLp.toLp 2 (star v) : EuclideanSpace ℂ (Fin k))‖ =
      ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin k))‖ := by
  simp only [EuclideanSpace.norm_eq, Pi.star_apply, norm_star]

/-- A matrix that acts as `X` on vectors `(a, −ia)` and as `b ↦ conj(Y b̄)` on vectors `(b, ib)`,
with `‖X‖ ≤ 1` and `‖Y‖ ≤ 1`, has norm at most `1`. -/
theorem norm_le_one_of_mulVec_embPlus_embMinus {N : Matrix (Fin (p + p)) (Fin (m + m)) ℂ}
    {X Y : Matrix (Fin p) (Fin m) ℂ} (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1)
    (hplus : ∀ a, N *ᵥ embPlus a = embPlus (X *ᵥ a))
    (hminus : ∀ b, N *ᵥ embMinus b = embMinus (star (Y *ᵥ star b))) : ‖N‖ ≤ 1 := by
  have hle (M : Matrix (Fin p) (Fin m) ℂ) (hM : ‖M‖ ≤ 1) (v : Fin m → ℂ) :
      ‖(WithLp.toLp 2 (M *ᵥ v) : EuclideanSpace ℂ (Fin p))‖ ≤
        ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin m))‖ := by
    have h := norm_toEuclideanLin_apply_le M (WithLp.toLp 2 v)
    rw [toLpLin_apply, WithLp.ofLp_toLp] at h
    exact h.trans (mul_le_of_le_one_left (norm_nonneg _) hM)
  rw [l2_opNorm_le_iff N zero_le_one]
  intro w
  obtain ⟨a, b, hab⟩ := exists_embPlus_add_embMinus w.ofLp
  have hNw : toEuclideanLin N w =
      WithLp.toLp 2 (embPlus (X *ᵥ a) + embMinus (star (Y *ᵥ star b))) := by
    rw [toLpLin_apply, ← hab, mulVec_add, hplus, hminus]
  have hw : w = WithLp.toLp 2 (embPlus a + embMinus b) := by
    rw [hab, WithLp.toLp_ofLp]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (hle X hX a) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (hle Y hY (star b)) 2
  rw [norm_toLp_star] at h2
  rw [one_mul, hNw, ← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, hw,
    norm_sq_embPlus_add_embMinus, norm_sq_embPlus_add_embMinus, norm_toLp_star]
  linarith

theorem sub_realify_mulVec_embPlus (z : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    (z • 1 - (realify A).map (toComplex ℝ)) *ᵥ embPlus v = embPlus ((z • 1 - A) *ᵥ v) := by
  rw [sub_mulVec, sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, one_mulVec, one_mulVec,
    realify_map_mulVec_embPlus, embPlus_sub, embPlus_smul]

theorem sub_realify_mulVec_embMinus (z : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    (z • 1 - (realify A).map (toComplex ℝ)) *ᵥ embMinus v =
      embMinus (star ((star z • 1 - A) *ᵥ star v)) := by
  rw [sub_mulVec, sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, one_mulVec, one_mulVec,
    realify_map_mulVec_embMinus, star_sub, star_smul, star_star, star_star, embMinus_sub,
    embMinus_smul]

theorem isUnit_det_sub_of_realify {z : ℂ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hr : IsUnit (z • 1 - (realify A).map (toComplex ℝ)).det) : IsUnit (z • 1 - A).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hzv⟩ := exists_mulVec_eq_zero_iff.mpr h0
  refine hr.ne_zero (exists_mulVec_eq_zero_iff.mp ⟨embPlus v, fun h ↦ hv ?_, ?_⟩)
  · exact (embPlus_add_embMinus_eq_zero (x := v) (y := 0)
      (by rw [h, embMinus_zero, add_zero])).1
  · rw [sub_realify_mulVec_embPlus, hzv, embPlus_zero]

theorem isUnit_det_star_sub_of_realify {z : ℂ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hr : IsUnit (z • 1 - (realify A).map (toComplex ℝ)).det) : IsUnit (star z • 1 - A).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hzv⟩ := exists_mulVec_eq_zero_iff.mpr h0
  refine hr.ne_zero (exists_mulVec_eq_zero_iff.mp ⟨embMinus (star v), fun h ↦ hv ?_, ?_⟩)
  · have h' := (embPlus_add_embMinus_eq_zero (x := 0) (y := star v)
      (by rw [h, embPlus_zero, zero_add])).2
    simpa using h'
  · rw [sub_realify_mulVec_embMinus, star_star, hzv, star_zero, embMinus_zero]

theorem isUnit_det_sub_realify {z : ℂ} {A : Matrix (Fin n) (Fin n) ℂ}
    (h1 : IsUnit (z • 1 - A).det) (h2 : IsUnit (star z • 1 - A).det) :
    IsUnit (z • 1 - (realify A).map (toComplex ℝ)).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨w, hw, hzw⟩ := exists_mulVec_eq_zero_iff.mpr h0
  obtain ⟨a, b, rfl⟩ := exists_embPlus_add_embMinus w
  rw [mulVec_add, sub_realify_mulVec_embPlus, sub_realify_mulVec_embMinus] at hzw
  obtain ⟨ha, hb⟩ := embPlus_add_embMinus_eq_zero hzw
  rw [star_eq_zero] at hb
  have ha0 : a = 0 := by
    by_contra hne
    exact h1.ne_zero (exists_mulVec_eq_zero_iff.mp ⟨a, hne, ha⟩)
  have hb0 : b = 0 := by
    by_contra hne
    exact h2.ne_zero (exists_mulVec_eq_zero_iff.mp ⟨star b, by simpa using hne, hb⟩)
  exact hw (by rw [ha0, hb0, embPlus_zero, embMinus_zero, add_zero])

theorem inv_mulVec_embPlus {z : ℂ} {A : Matrix (Fin n) (Fin n) ℂ} (hz : IsUnit (z • 1 - A).det)
    (hr : IsUnit (z • 1 - (realify A).map (toComplex ℝ)).det) (y : Fin n → ℂ) :
    (z • 1 - (realify A).map (toComplex ℝ))⁻¹ *ᵥ embPlus y = embPlus ((z • 1 - A)⁻¹ *ᵥ y) := by
  have h := sub_realify_mulVec_embPlus z A ((z • 1 - A)⁻¹ *ᵥ y)
  rw [mulVec_mulVec, mul_nonsing_inv _ hz, one_mulVec] at h
  rw [← h, mulVec_mulVec, nonsing_inv_mul _ hr, one_mulVec]

theorem inv_mulVec_embMinus {z : ℂ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hz : IsUnit (star z • 1 - A).det) (hr : IsUnit (z • 1 - (realify A).map (toComplex ℝ)).det)
    (y : Fin n → ℂ) :
    (z • 1 - (realify A).map (toComplex ℝ))⁻¹ *ᵥ embMinus y =
      embMinus (star ((star z • 1 - A)⁻¹ *ᵥ star y)) := by
  have h := sub_realify_mulVec_embMinus z A (star ((star z • 1 - A)⁻¹ *ᵥ star y))
  rw [star_star, mulVec_mulVec, mul_nonsing_inv _ hz, one_mulVec, star_star] at h
  rw [← h, mulVec_mulVec, nonsing_inv_mul _ hr, one_mulVec]

namespace LinearSystem

/-- The realification `T_ℝ ∈ Σ(2m, 2n, 2p; ℝ)` of a complex system: `T` acting on
`ℂ^k ≅ ℝ^k × ℝ^k`. -/
@[simps]
def realify (T : LinearSystem ℂ m n p) : LinearSystem ℝ (m + m) (n + n) (p + p) where
  A := _root_.LureStability.realify T.A
  B := _root_.LureStability.realify T.B
  C := _root_.LureStability.realify T.C
  D := _root_.LureStability.realify T.D

/-- The realification of an observable system is observable. -/
theorem Observable.realify {T : LinearSystem ℂ m n p} (h : T.Observable) :
    T.realify.Observable := by
  rw [observable_iff] at h ⊢
  intro ξ hξ
  obtain ⟨a, ha⟩ := exists_embPlus_add_embMinus_star ξ
  have hk (t : ℕ) : (T.C * T.A ^ t) *ᵥ a = 0 := by
    have h1 : (T.realify.C * T.realify.A ^ t).map (toComplex ℝ) *ᵥ
        (embPlus a + embMinus (star a)) = 0 := by
      rw [ha, mulVec_smul]
      funext i
      simp only [Pi.smul_apply, ← RingHom.map_mulVec, hξ t, Pi.zero_apply, map_zero, smul_zero]
    simp only [Matrix.map_mul, Matrix.map_pow, mulVec_add, ← mulVec_mulVec, realify_A, realify_C,
      realify_map_pow_mulVec_embPlus, realify_map_pow_mulVec_embMinus,
      realify_map_mulVec_embPlus, realify_map_mulVec_embMinus, star_star] at h1
    rw [← mulVec_mulVec]
    exact (embPlus_add_embMinus_eq_zero h1).1
  rw [h a hk, star_zero, embPlus_zero, embMinus_zero, add_zero] at ha
  funext i
  have hi := congrFun ha i
  simp only [Pi.zero_apply, Pi.smul_apply, Function.comp_apply, toComplex_real_apply,
    smul_eq_mul] at hi
  have hi' : (ξ i : ℂ) = 0 := by linear_combination (-1 / 2 : ℂ) * hi
  rw [Pi.zero_apply]
  exact_mod_cast hi'

/-- The realification of a controllable system is controllable, by duality: the realification of
`M*` is the transpose of the realification of `M`. -/
theorem Controllable.realify {T : LinearSystem ℂ m n p} (h : T.Controllable) :
    T.realify.Controllable := by
  have h' : T.dual.Observable := by
    change (controllabilityMatrix T.dual.dual.A T.dual.dual.B).rank = n
    simp only [dual_A, dual_B, dual_C, conjTranspose_conjTranspose]
    exact h
  have h2 := Observable.realify h'
  change (controllabilityMatrix T.dual.realify.dual.A T.dual.realify.dual.B).rank = n + n at h2
  simp only [dual_A, dual_B, dual_C, realify_A, realify_C, realify_conjTranspose,
    conjTranspose_conjTranspose] at h2
  exact h2

/-- `‖G‖_H∞ ≤ 1` passes to the realification. -/
theorem hInfNorm_realify_le_one {T : LinearSystem ℂ m n p}
    (hG : hInfNorm T.transferFunction ≤ 1) :
    hInfNorm T.realify.complexify.transferFunction ≤ 1 := by
  rw [← ENNReal.ofReal_one, hInfNorm_le_ofReal_iff zero_le_one] at hG ⊢
  intro z hz
  have hz' : 1 < ‖star z‖ := by rwa [norm_star]
  have hjunk (w : ℂ) (hw : ¬IsUnit (w • 1 - T.A).det) : T.transferFunction w = T.D := by
    rw [transferFunction, nonsing_inv_apply_not_isUnit _ hw, Matrix.mul_zero, Matrix.zero_mul,
      zero_add]
  by_cases hr : IsUnit (z • 1 - (_root_.LureStability.realify T.A).map (toComplex ℝ)).det
  · have h1 := isUnit_det_sub_of_realify hr
    have h2 := isUnit_det_star_sub_of_realify hr
    refine norm_le_one_of_mulVec_embPlus_embMinus (hG z hz) (hG (star z) hz') (fun a ↦ ?_)
      (fun b ↦ ?_)
    · simp only [transferFunction, complexify_A, complexify_B, complexify_C, complexify_D,
        realify_A, realify_B, realify_C, realify_D, add_mulVec, ← mulVec_mulVec,
        realify_map_mulVec_embPlus, inv_mulVec_embPlus h1 hr, embPlus_add]
    · simp only [transferFunction, complexify_A, complexify_B, complexify_C, complexify_D,
        realify_A, realify_B, realify_C, realify_D, add_mulVec, ← mulVec_mulVec,
        realify_map_mulVec_embMinus, star_star, inv_mulVec_embMinus h2 hr, embMinus_add, star_add]
  · have hD : ‖T.D‖ ≤ 1 := by
      by_cases h1 : IsUnit (z • 1 - T.A).det
      · by_cases h2 : IsUnit (star z • 1 - T.A).det
        · exact absurd (isUnit_det_sub_realify h1 h2) hr
        · rw [← hjunk _ h2]
          exact hG _ hz'
      · rw [← hjunk _ h1]
        exact hG _ hz
    have hGr : T.realify.complexify.transferFunction z =
        (_root_.LureStability.realify T.D).map (toComplex ℝ) := by
      rw [transferFunction, complexify_A, realify_A, nonsing_inv_apply_not_isUnit _ hr,
        Matrix.mul_zero, Matrix.zero_mul, zero_add, complexify_D, realify_D]
    rw [hGr]
    exact norm_le_one_of_mulVec_embPlus_embMinus hD hD (realify_map_mulVec_embPlus T.D)
      (realify_map_mulVec_embMinus T.D)

end LinearSystem

end LureStability
