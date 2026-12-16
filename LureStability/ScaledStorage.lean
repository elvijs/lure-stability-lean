module

public import LureStability.Controllability
public import Mathlib.Analysis.Matrix.Order

/-!
# Storage functions of the scaled system

The first half of the derivation of Lemma 2.2.4 (p. 22) from Lemma 2.2.3. The thesis cites
Lemma 2.2.4 from Haddad and Bernstein [22, Lemma 3.1]: a controllable and observable system with
`‖G‖_H∞ ≤ 1` has a storage function `V(ξ) := ⟨Pξ, ξ⟩` with
`V(Aξ + Bu) − V(ξ) ≤ ‖u‖² − ‖Cξ + Du‖²`. Lemma 2.2.3 needs `‖G(z₀)‖ < 1` for some `|z₀| = 1`,
which may fail here, so the derivation scales the state instead.

* `BoundedRealLemma.exists_storage_scaled`: let `σ > 1` exceed the modulus of every eigenvalue of
  `A`. Then `A/σ` is Schur stable (`schurStable_inv_smul`), and `(A/σ, B/σ, C, D)` has transfer
  function `z ↦ G(σz)` (`LinearSystem.transferFunction_scaleState`). Lemma 2.2.5 in its general
  form, with `ρ := 1/σ`, gives a positive semi-definite `P` with
  `V(Aξ + Bu) − σ²V(ξ) ≤ σ²‖u‖² − ‖Cξ + Du‖²` for all `ξ` and `u`.
* `LinearSystem.Controllable.exists_norm_le`: for a controllable system there is `K ≥ 0` such
  that every positive semi-definite `P` with `V(Aξ + Bu) ≤ σ²V(ξ) + σ²‖u‖²` for all `ξ` and `u`,
  for some `σ ≥ 1`, has `‖P‖ ≤ σ^{2n}K`. From the origin, the inputs `v_{t−1}, …, v₀` reach
  `Σᵢ AⁱBvᵢ`, and `V(Σᵢ AⁱBvᵢ) ≤ σ^{2t} Σᵢ ‖vᵢ‖²` (`re_inner_reachable_le`). With
  `W := Σ_{k<n} AᵏB(AᵏB)*`, which is invertible by controllability, the inputs `vₖ := (AᵏB)*W⁻¹ξ`
  reach `ξ` with `Σₖ ‖vₖ‖² ≤ K‖ξ‖²`.

The second half lets `σ` decrease to `max(1, ρ(A))` along a convergent sequence of storage
functions, and uses observability to show that the limit is at `σ = 1`.
-/

@[expose] public section

open Matrix RCLike
open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator ENNReal

namespace LureStability

variable {𝕜 : Type*} [RCLike 𝕜] {m n p : ℕ}

/-- `(cM)⁻¹ = c⁻¹M⁻¹` for `c ≠ 0`, including when `M` is singular and both sides vanish. -/
theorem nonsing_inv_smul {c : ℂ} (hc : c ≠ 0) (M : Matrix (Fin n) (Fin n) ℂ) :
    (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  by_cases h : IsUnit M.det
  · refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
      nonsing_inv_mul _ h]
  · have h' : ¬IsUnit (c • M).det := by
      rw [isUnit_iff_ne_zero, not_not] at h ⊢
      rw [det_smul, h, mul_zero]
    rw [nonsing_inv_apply_not_isUnit _ h, nonsing_inv_apply_not_isUnit _ h', smul_zero]

/-- `A/σ` is Schur stable when every eigenvalue of `A` has modulus less than `σ`. -/
theorem schurStable_inv_smul {A : Matrix (Fin n) (Fin n) ℂ} {σ : ℝ} (hσ : 0 < σ)
    (hA : ∀ μ ∈ spectrum ℂ A, ‖μ‖ < σ) : SchurStable ((σ : ℂ)⁻¹ • A) := by
  have hc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  rw [schurStable_iff_det]
  intro z hz hdet
  have h1 : z • (1 : Matrix (Fin n) (Fin n) ℂ) - (σ : ℂ)⁻¹ • A =
      (σ : ℂ)⁻¹ • (((σ : ℂ) * z) • 1 - A) := by
    rw [smul_sub, smul_smul, inv_mul_cancel_left₀ hc]
  rw [h1, det_smul] at hdet
  have hmem : (σ : ℂ) * z ∈ spectrum ℂ A := mem_spectrum_iff_det.mpr
    ((mul_eq_zero.mp hdet).resolve_left (pow_ne_zero _ (inv_ne_zero hc)))
  have hlt := hA _ hmem
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ.le] at hlt
  nlinarith

namespace LinearSystem

/-- `(cA, cB, C, D)`: the system with its state equation scaled by `c`. For `c = 1/σ`, its
transfer function is `z ↦ G(σz)`. -/
@[simps]
def scaleState (S : LinearSystem 𝕜 m n p) (c : 𝕜) : LinearSystem 𝕜 m n p where
  A := c • S.A
  B := c • S.B
  C := S.C
  D := S.D

/-- The transfer function of `(cA, cB, C, D)` is `z ↦ G(z/c)`, as
`(zI − cA)⁻¹c = ((z/c)I − A)⁻¹`. -/
theorem transferFunction_scaleState (T : LinearSystem ℂ m n p) {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    (T.scaleState c).transferFunction z = T.transferFunction (c⁻¹ * z) := by
  have h : z • (1 : Matrix (Fin n) (Fin n) ℂ) - c • T.A = c • ((c⁻¹ * z) • 1 - T.A) := by
    rw [smul_sub, smul_smul, mul_inv_cancel_left₀ hc]
  rw [transferFunction, transferFunction, scaleState_A, scaleState_B, scaleState_C,
    scaleState_D, h, nonsing_inv_smul hc]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]

end LinearSystem

/-- Lemma 2.2.5 in its general form, applied to `(A/σ, B/σ, C, D)`. Let `‖G‖_H∞ ≤ 1` and let
`σ > 1` exceed the modulus of every eigenvalue of `A`. Then some positive semi-definite `P` makes
`V(ξ) := ⟨Pξ, ξ⟩` satisfy `V(Aξ + Bu) − σ²V(ξ) ≤ σ²‖u‖² − ‖Cξ + Du‖²` for all `ξ` and `u`. -/
theorem BoundedRealLemma.exists_storage_scaled (hBRL : BoundedRealLemma)
    (S : LinearSystem ℂ m n p) (hG : hInfNorm S.transferFunction ≤ 1) {σ : ℝ} (hσ : 1 < σ)
    (hA : ∀ μ ∈ spectrum ℂ S.A, ‖μ‖ < σ) :
    ∃ P : Matrix (Fin n) (Fin n) ℂ, P.PosSemidef ∧
      ∀ ξ u, re ⟪toEuclideanLin S.A ξ + toEuclideanLin S.B u,
          toEuclideanLin P (toEuclideanLin S.A ξ + toEuclideanLin S.B u)⟫_ℂ -
        σ ^ 2 * re ⟪ξ, toEuclideanLin P ξ⟫_ℂ ≤
          σ ^ 2 * ‖u‖ ^ 2 - ‖toEuclideanLin S.C ξ + toEuclideanLin S.D u‖ ^ 2 := by
  have hσ0 : 0 < σ := one_pos.trans hσ
  have hc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ0.ne'
  have hle : ∀ z : ℂ, 1 < ‖z‖ → ‖S.transferFunction z‖ ≤ 1 := by
    rw [← ENNReal.ofReal_one, hInfNorm_le_ofReal_iff zero_le_one] at hG
    exact hG
  -- `|σz| > 1` whenever `|z| ≥ 1`, so `G(σz)` lies in the closed unit ball.
  have hbound : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖S.transferFunction (σ * z)‖ ≤ 1 := fun z hz ↦ by
    refine hle _ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ0.le]
    nlinarith
  have hT : ∀ z, (S.scaleState (σ : ℂ)⁻¹).complexify.transferFunction z =
      S.transferFunction (σ * z) := fun z ↦ by
    rw [LinearSystem.complexify_complex,
      LinearSystem.transferFunction_scaleState _ (inv_ne_zero hc), inv_inv]
  have hAs : SchurStable (S.scaleState (σ : ℂ)⁻¹).A := schurStable_inv_smul hσ0 hA
  have hTS : (S.scaleState (σ : ℂ)⁻¹).Stabilizable :=
    ⟨0, by rw [Matrix.mul_zero, add_zero]; exact hAs⟩
  have hTD : (S.scaleState (σ : ℂ)⁻¹).Detectable :=
    LinearSystem.detectable_iff.mpr ⟨0, by rw [Matrix.zero_mul, add_zero]; exact hAs⟩
  have hTG : hInfNorm (S.scaleState (σ : ℂ)⁻¹).complexify.transferFunction ≤
      ENNReal.ofReal (1 / σ⁻¹) := by
    rw [one_div, inv_inv, hInfNorm_le_ofReal_iff hσ0.le]
    intro z hz
    rw [hT]
    exact (hbound z hz.le).trans hσ.le
  have hTz₀ : ∃ z₀ : ℂ, ‖z₀‖ = 1 ∧
      ‖(S.scaleState (σ : ℂ)⁻¹).complexify.transferFunction z₀‖ < 1 / σ⁻¹ := by
    refine ⟨1, norm_one, ?_⟩
    rw [one_div, inv_inv, hT]
    exact (hbound 1 norm_one.ge).trans_lt hσ
  obtain ⟨P, hP, -, hdiss⟩ :=
    hBRL.exists_storage_of_le _ hTS hTD (inv_pos.mpr hσ0) hTG hTz₀
  refine ⟨P, hP, fun ξ u ↦ ?_⟩
  -- The dissipation inequality of the scaled system, multiplied by `σ²`.
  have hx : toEuclideanLin (S.scaleState (σ : ℂ)⁻¹).A ξ +
      toEuclideanLin (S.scaleState (σ : ℂ)⁻¹).B u =
        (σ : ℂ)⁻¹ • (toEuclideanLin S.A ξ + toEuclideanLin S.B u) := by
    rw [LinearSystem.scaleState_A, LinearSystem.scaleState_B, map_smul, map_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, smul_add]
  have hV : ∀ y, re ⟪(σ : ℂ)⁻¹ • y, toEuclideanLin P ((σ : ℂ)⁻¹ • y)⟫_ℂ =
      σ⁻¹ ^ 2 * re ⟪y, toEuclideanLin P y⟫_ℂ := fun y ↦ by
    rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc,
      ← Complex.normSq_eq_conj_mul_self, RCLike.re_to_complex, RCLike.re_to_complex,
      Complex.re_ofReal_mul, Complex.normSq_eq_norm_sq, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hσ0.le]
  have hσ2 : σ ^ 2 * σ⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hσ0.ne', one_pow]
  have h := hdiss ξ u
  rw [hx, hV, LinearSystem.scaleState_C, LinearSystem.scaleState_D] at h
  have h2 := mul_le_mul_of_nonneg_left h (sq_nonneg σ)
  rw [mul_sub, mul_sub, ← mul_assoc, ← mul_assoc, hσ2, one_mul, one_mul] at h2
  exact h2

open scoped MatrixOrder in
/-- A positive semi-definite `P` with `⟨Pξ, ξ⟩ ≤ c‖ξ‖²` for all `ξ` has `‖P‖ ≤ c`. Writing
`P = L*L`, `⟨Pξ, ξ⟩ = ‖Lξ‖²`, so `‖L‖ ≤ √c` and `‖P‖ = ‖L‖² ≤ c`. -/
theorem norm_le_of_re_inner_le {P : Matrix (Fin n) (Fin n) ℂ} (hP : P.PosSemidef) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ ξ, re ⟪ξ, toEuclideanLin P ξ⟫_ℂ ≤ c * ‖ξ‖ ^ 2) : ‖P‖ ≤ c := by
  obtain ⟨L, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP.nonneg
  have hL : ∀ ξ, ‖toEuclideanLin L ξ‖ ≤ Real.sqrt c * ‖ξ‖ := fun ξ ↦ by
    have h1 := h ξ
    rw [star_eq_conjTranspose, toLpLin_mul_same, LinearMap.comp_apply,
      toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq] at h1
    calc ‖toEuclideanLin L ξ‖ = Real.sqrt (‖toEuclideanLin L ξ‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (c * ‖ξ‖ ^ 2) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt c * ‖ξ‖ := by rw [Real.sqrt_mul hc, Real.sqrt_sq (norm_nonneg _)]
  have hLn := (l2_opNorm_le_iff L (Real.sqrt_nonneg c)).mpr hL
  rw [star_eq_conjTranspose, l2_opNorm_conjTranspose_mul_self]
  calc ‖L‖ * ‖L‖ ≤ Real.sqrt c * Real.sqrt c :=
        mul_le_mul hLn hLn (norm_nonneg _) (Real.sqrt_nonneg c)
    _ = c := Real.mul_self_sqrt hc

/-- Steering from the origin. Let `V(Aξ + Bu) ≤ σ²V(ξ) + σ²‖u‖²` for all `ξ` and `u`, with
`σ ≥ 1`. From the origin, the inputs `v_{t−1}, …, v₀` reach `Σᵢ AⁱBvᵢ`, and
`V(Σᵢ AⁱBvᵢ) ≤ σ^{2t} Σᵢ ‖vᵢ‖²`. -/
theorem re_inner_reachable_le {A : Matrix (Fin n) (Fin n) ℂ} {B : Matrix (Fin n) (Fin m) ℂ}
    {P : Matrix (Fin n) (Fin n) ℂ} {σ : ℝ} (hσ : 1 ≤ σ)
    (h : ∀ ξ u, re ⟪toEuclideanLin A ξ + toEuclideanLin B u,
        toEuclideanLin P (toEuclideanLin A ξ + toEuclideanLin B u)⟫_ℂ ≤
      σ ^ 2 * re ⟪ξ, toEuclideanLin P ξ⟫_ℂ + σ ^ 2 * ‖u‖ ^ 2)
    (t : ℕ) (v : Fin t → EuclideanSpace ℂ (Fin m)) :
    re ⟪∑ i : Fin t, toEuclideanLin (A ^ (i : ℕ) * B) (v i),
        toEuclideanLin P (∑ i : Fin t, toEuclideanLin (A ^ (i : ℕ) * B) (v i))⟫_ℂ ≤
      σ ^ (2 * t) * ∑ i, ‖v i‖ ^ 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    -- `Σ_{i ≤ t} AⁱBvᵢ = A(Σ_{i < t} AⁱBv_{i+1}) + Bv₀`: one step from the state reached by
    -- `v_t, …, v₁`.
    have hsum : ∑ i : Fin (t + 1), toEuclideanLin (A ^ (i : ℕ) * B) (v i) =
        toEuclideanLin B (v 0) +
          toEuclideanLin A (∑ i : Fin t, toEuclideanLin (A ^ (i : ℕ) * B) (v i.succ)) := by
      rw [Fin.sum_univ_succ, map_sum]
      congr 1
      · rw [Fin.val_zero, pow_zero, Matrix.one_mul]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Fin.val_succ, pow_succ', Matrix.mul_assoc, toLpLin_mul_same 2 A, LinearMap.comp_apply]
    have h1 := h (∑ i : Fin t, toEuclideanLin (A ^ (i : ℕ) * B) (v i.succ)) (v 0)
    have e1 := mul_le_mul_of_nonneg_left (ih fun i ↦ v i.succ) (sq_nonneg σ)
    have e2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hσ : 1 ≤ σ ^ (2 * t))
      (mul_nonneg (sq_nonneg σ) (sq_nonneg ‖v 0‖))
    rw [hsum, add_comm (toEuclideanLin B (v 0)), Fin.sum_univ_succ,
      show σ ^ (2 * (t + 1)) = σ ^ 2 * σ ^ (2 * t) by ring]
    linarith

/-- `MM* = Σ_{k<n} AᵏB(AᵏB)*` for the controllability matrix `M := [B AB ⋯ A^{n−1}B]`. -/
theorem controllabilityMatrix_mul_conjTranspose (A : Matrix (Fin n) (Fin n) 𝕜)
    (B : Matrix (Fin n) (Fin m) 𝕜) :
    controllabilityMatrix A B * (controllabilityMatrix A B)ᴴ =
      ∑ k : Fin n, (A ^ (k : ℕ) * B) * (A ^ (k : ℕ) * B)ᴴ := by
  ext i i'
  rw [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_apply]
  rfl

/-- Controllability bounds storage functions. For a controllable system there is `K ≥ 0` such
that every positive semi-definite `P` with `V(Aξ + Bu) ≤ σ²V(ξ) + σ²‖u‖²` for all `ξ` and `u`,
for some `σ ≥ 1`, has `‖P‖ ≤ σ^{2n}K`. With `W := Σ_{k<n} AᵏB(AᵏB)*`, the inputs
`vₖ := (AᵏB)*W⁻¹ξ` steer the origin to `ξ` in `n` steps with `Σₖ ‖vₖ‖² ≤ K‖ξ‖²`. -/
theorem LinearSystem.Controllable.exists_norm_le {S : LinearSystem ℂ m n p}
    (hS : S.Controllable) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ σ : ℝ, 1 ≤ σ → ∀ P : Matrix (Fin n) (Fin n) ℂ, P.PosSemidef →
      (∀ ξ u, re ⟪toEuclideanLin S.A ξ + toEuclideanLin S.B u,
          toEuclideanLin P (toEuclideanLin S.A ξ + toEuclideanLin S.B u)⟫_ℂ ≤
        σ ^ 2 * re ⟪ξ, toEuclideanLin P ξ⟫_ℂ + σ ^ 2 * ‖u‖ ^ 2) →
      ‖P‖ ≤ σ ^ (2 * n) * K := by
  obtain ⟨W, hW⟩ : ∃ W, W = ∑ k : Fin n, (S.A ^ (k : ℕ) * S.B) * (S.A ^ (k : ℕ) * S.B)ᴴ :=
    ⟨_, rfl⟩
  have hdet : IsUnit W.det := by
    refine isUnit_iff_ne_zero.mpr (det_ne_zero_of_rank_eq ?_)
    rw [hW, ← controllabilityMatrix_mul_conjTranspose, rank_self_mul_conjTranspose]
    exact hS
  have hK : 0 ≤ (∑ k : Fin n, ‖(S.A ^ (k : ℕ) * S.B)ᴴ‖ ^ 2) * ‖W⁻¹‖ ^ 2 :=
    mul_nonneg (Finset.sum_nonneg fun k _ ↦ sq_nonneg _) (sq_nonneg _)
  refine ⟨_, hK, fun σ hσ P hP h ↦ ?_⟩
  refine norm_le_of_re_inner_le hP (mul_nonneg (pow_nonneg (zero_le_one.trans hσ) _) hK)
    fun ξ ↦ ?_
  -- The inputs `vₖ := (AᵏB)*W⁻¹ξ` steer the origin to `Σₖ AᵏBvₖ = WW⁻¹ξ = ξ`.
  have hterm : ∀ k : Fin n, toEuclideanLin (S.A ^ (k : ℕ) * S.B)
      (toEuclideanLin (S.A ^ (k : ℕ) * S.B)ᴴ (toEuclideanLin W⁻¹ ξ)) =
        toEuclideanLin ((S.A ^ (k : ℕ) * S.B) * (S.A ^ (k : ℕ) * S.B)ᴴ)
          (toEuclideanLin W⁻¹ ξ) := fun k ↦ by
    rw [toLpLin_mul_same 2 (S.A ^ (k : ℕ) * S.B), LinearMap.comp_apply]
  have hξ : ∑ k : Fin n, toEuclideanLin (S.A ^ (k : ℕ) * S.B)
      (toEuclideanLin (S.A ^ (k : ℕ) * S.B)ᴴ (toEuclideanLin W⁻¹ ξ)) = ξ := by
    calc _ = ∑ k : Fin n, toEuclideanLin ((S.A ^ (k : ℕ) * S.B) * (S.A ^ (k : ℕ) * S.B)ᴴ)
          (toEuclideanLin W⁻¹ ξ) := Finset.sum_congr rfl fun k _ ↦ hterm k
      _ = toEuclideanLin W (toEuclideanLin W⁻¹ ξ) := by
          rw [hW, map_sum, LinearMap.sum_apply]
      _ = ξ := by
          rw [← LinearMap.comp_apply, ← toLpLin_mul_same, mul_nonsing_inv _ hdet, toLpLin_one,
            LinearMap.id_apply]
  have hV := re_inner_reachable_le hσ h n
    fun k ↦ toEuclideanLin (S.A ^ (k : ℕ) * S.B)ᴴ (toEuclideanLin W⁻¹ ξ)
  rw [hξ] at hV
  -- Each input has `‖vₖ‖ ≤ ‖(AᵏB)*‖‖W⁻¹‖‖ξ‖`.
  have hv : ∀ k : Fin n,
      ‖toEuclideanLin (S.A ^ (k : ℕ) * S.B)ᴴ (toEuclideanLin W⁻¹ ξ)‖ ^ 2 ≤
        ‖(S.A ^ (k : ℕ) * S.B)ᴴ‖ ^ 2 * (‖W⁻¹‖ ^ 2 * ‖ξ‖ ^ 2) := fun k ↦ by
    have h1 : ‖toEuclideanLin (S.A ^ (k : ℕ) * S.B)ᴴ (toEuclideanLin W⁻¹ ξ)‖ ≤
        ‖(S.A ^ (k : ℕ) * S.B)ᴴ‖ * (‖W⁻¹‖ * ‖ξ‖) :=
      (norm_toEuclideanLin_apply_le _ _).trans
        (mul_le_mul_of_nonneg_left (norm_toEuclideanLin_apply_le W⁻¹ ξ) (norm_nonneg _))
    calc _ ≤ (‖(S.A ^ (k : ℕ) * S.B)ᴴ‖ * (‖W⁻¹‖ * ‖ξ‖)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = _ := by ring
  calc re ⟪ξ, toEuclideanLin P ξ⟫_ℂ
      ≤ σ ^ (2 * n) * ∑ k : Fin n,
          ‖toEuclideanLin (S.A ^ (k : ℕ) * S.B)ᴴ (toEuclideanLin W⁻¹ ξ)‖ ^ 2 := hV
    _ ≤ σ ^ (2 * n) * ∑ k : Fin n,
          ‖(S.A ^ (k : ℕ) * S.B)ᴴ‖ ^ 2 * (‖W⁻¹‖ ^ 2 * ‖ξ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hv k)
          (pow_nonneg (zero_le_one.trans hσ) _)
    _ = σ ^ (2 * n) * ((∑ k : Fin n, ‖(S.A ^ (k : ℕ) * S.B)ᴴ‖ ^ 2) * ‖W⁻¹‖ ^ 2) * ‖ξ‖ ^ 2 := by
        rw [← Finset.sum_mul]
        ring

end LureStability
