module

public import LureStability.BoundedRealQuadraticForm
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Controllability and observability

The remaining notions of Definition 2.1.1 (p. 19). A system `(A, B, C, D) ∈ Σ(m, n, p; 𝕜)` is
controllable if `rank [B AB ⋯ A^{n−1}B] = n`, and observable if its dual `(A*, C*, B*, D*)` is
controllable, that is, if `rank [C* A*C* ⋯ (A*)^{n−1}C*] = n`.

* `LinearSystem.controllable_iff` and `LinearSystem.observable_iff` give the kernel forms: `0` is
  the only `w` with `wᵀAᵏB = 0` for all `k`, and the only `ξ` with `CAᵏξ = 0` for all `k`. They
  follow from rank–nullity and the Cayley–Hamilton theorem.
* Controllability passes from `(A, B)` to `(A + BF, BG)` for every `F` and every invertible `G`
  (`rank_controllabilityMatrix_add_mul`). Loop shifting and output scaling act on the system or
  on its dual in this way, so they preserve controllability and observability.
* Complexification preserves both: a matrix `M` with `n` rows has rank `n` exactly when
  `det(MM*) ≠ 0`, and complexification does not change that determinant.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace LureStability

variable {𝕜 : Type*} [RCLike 𝕜] {m n p : ℕ}

/-- Rank–nullity: a matrix with `n` columns has rank `n` exactly when its kernel is trivial. -/
theorem rank_eq_iff_forall_mulVec_eq_zero {ι : Type*} (M : Matrix ι (Fin n) 𝕜) :
    M.rank = n ↔ ∀ v, M *ᵥ v = 0 → v = 0 := by
  have h := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at h
  have hker : LinearMap.ker M.mulVecLin = ⊥ ↔ ∀ v, M *ᵥ v = 0 → v = 0 := LinearMap.ker_eq_bot'
  rw [Matrix.rank, ← hker, ← Submodule.finrank_eq_zero]
  constructor <;> intro <;> omega

/-- A square matrix of full rank has a nonzero determinant. -/
theorem det_ne_zero_of_rank_eq {M : Matrix (Fin n) (Fin n) 𝕜} (h : M.rank = n) : M.det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hMv⟩ := exists_mulVec_eq_zero_iff.mpr h0
  exact hv ((rank_eq_iff_forall_mulVec_eq_zero M).mp h v hMv)

/-- The controllability matrix `[B AB ⋯ A^{n−1}B] ∈ 𝕜^{n×nm}` of `(A, B)`. Its column `(k, j)` is
column `j` of `AᵏB`; the order of the columns does not affect the rank. -/
def controllabilityMatrix (A : Matrix (Fin n) (Fin n) 𝕜) (B : Matrix (Fin n) (Fin m) 𝕜) :
    Matrix (Fin n) (Fin n × Fin m) 𝕜 :=
  of fun i kj ↦ (A ^ (kj.1 : ℕ) * B) i kj.2

/-- A row vector annihilates `[B AB ⋯ A^{n−1}B]` exactly when it annihilates each block `AᵏB`. -/
theorem vecMul_controllabilityMatrix_eq_zero_iff {A : Matrix (Fin n) (Fin n) 𝕜}
    {B : Matrix (Fin n) (Fin m) 𝕜} {w : Fin n → 𝕜} :
    w ᵥ* controllabilityMatrix A B = 0 ↔ ∀ k : Fin n, w ᵥ* (A ^ (k : ℕ) * B) = 0 := by
  constructor
  · intro h k
    funext j
    exact congrFun h (k, j)
  · intro h
    funext kj
    exact congrFun (h kj.1) kj.2

open Polynomial in
/-- Cayley–Hamilton: a row vector that annihilates `AᵏB` for every `k < n` annihilates `AᵏB` for
every `k`, as `Aᵏ` is a linear combination of `I, A, …, A^{n−1}`. -/
theorem vecMul_pow_mul_eq_zero {A : Matrix (Fin n) (Fin n) 𝕜} {B : Matrix (Fin n) (Fin m) 𝕜}
    {w : Fin n → 𝕜} (h : ∀ k : Fin n, w ᵥ* (A ^ (k : ℕ) * B) = 0) (k : ℕ) :
    w ᵥ* (A ^ k * B) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim w 0, zero_vecMul]
  have hne : A.charpoly ≠ 1 := by
    intro h1
    have h2 := A.charpoly_natDegree_eq_dim
    rw [h1, natDegree_one, Fintype.card_fin] at h2
    omega
  have hdeg : (X ^ k %ₘ A.charpoly).natDegree < n := by
    calc (X ^ k %ₘ A.charpoly).natDegree < A.charpoly.natDegree :=
          natDegree_modByMonic_lt _ A.charpoly_monic hne
      _ = n := by rw [charpoly_natDegree_eq_dim, Fintype.card_fin]
  rw [Matrix.pow_eq_aeval_mod_charpoly, aeval_eq_sum_range' hdeg, Matrix.sum_mul, vecMul_sum]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Matrix.smul_mul, vecMul_smul,
    show w ᵥ* (A ^ i * B) = 0 from h ⟨i, Finset.mem_range.mp hi⟩, smul_zero]

/-- `rank [B AB ⋯ A^{n−1}B] = n` exactly when `0` is the only `w` with `wᵀAᵏB = 0` for all `k`. -/
theorem rank_controllabilityMatrix_eq_iff {A : Matrix (Fin n) (Fin n) 𝕜}
    {B : Matrix (Fin n) (Fin m) 𝕜} : (controllabilityMatrix A B).rank = n ↔
      ∀ w : Fin n → 𝕜, (∀ k : ℕ, w ᵥ* (A ^ k * B) = 0) → w = 0 := by
  rw [← rank_transpose, rank_eq_iff_forall_mulVec_eq_zero]
  simp only [mulVec_transpose, vecMul_controllabilityMatrix_eq_zero_iff]
  constructor
  · intro h w hw
    exact h w fun k ↦ hw k
  · intro h w hw
    exact h w (vecMul_pow_mul_eq_zero hw)

/-- If `w` annihilates `AᵏB` for every `k`, then `w(A + BF)ᵏ = wAᵏ` for every `k`. -/
theorem vecMul_add_mul_pow {A : Matrix (Fin n) (Fin n) 𝕜} {B : Matrix (Fin n) (Fin m) 𝕜}
    (F : Matrix (Fin m) (Fin n) 𝕜) {w : Fin n → 𝕜} (hw : ∀ k : ℕ, w ᵥ* (A ^ k * B) = 0)
    (k : ℕ) : w ᵥ* (A + B * F) ^ k = w ᵥ* A ^ k := by
  induction k with
  | zero => simp only [pow_zero]
  | succ k ih =>
    rw [pow_succ, pow_succ, ← vecMul_vecMul w ((A + B * F) ^ k), ih, vecMul_add,
      ← vecMul_vecMul (w ᵥ* A ^ k) B F, vecMul_vecMul w (A ^ k) B, hw k, zero_vecMul, add_zero,
      vecMul_vecMul]

/-- Controllability passes from `(A, B)` to `(A + BF, BG)` for every `F` and every invertible
`G`. Since `A = (A + BF) + BG(−G⁻¹F)`, a row vector annihilating every `(A + BF)ᵏBG` also has
`wAᵏ = w(A + BF)ᵏ`, and hence annihilates every `AᵏB`. -/
theorem rank_controllabilityMatrix_add_mul {A : Matrix (Fin n) (Fin n) 𝕜}
    {B : Matrix (Fin n) (Fin m) 𝕜} (F : Matrix (Fin m) (Fin n) 𝕜) {G : Matrix (Fin m) (Fin m) 𝕜}
    (hG : IsUnit G.det) (h : (controllabilityMatrix A B).rank = n) :
    (controllabilityMatrix (A + B * F) (B * G)).rank = n := by
  rw [rank_controllabilityMatrix_eq_iff] at h ⊢
  intro w hw
  refine h w fun k ↦ ?_
  have hA : A + B * F + B * G * -(G⁻¹ * F) = A := by
    rw [Matrix.mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc G, mul_nonsing_inv _ hG,
      Matrix.one_mul, add_neg_cancel_right]
  have hk := vecMul_add_mul_pow (-(G⁻¹ * F)) hw k
  rw [hA] at hk
  calc w ᵥ* (A ^ k * B) = w ᵥ* ((A + B * F) ^ k * (B * G)) ᵥ* G⁻¹ := by
        rw [← vecMul_vecMul w (A ^ k), hk, vecMul_vecMul, vecMul_vecMul, Matrix.mul_assoc,
          Matrix.mul_assoc, mul_nonsing_inv _ hG, Matrix.mul_one]
    _ = 0 := by rw [hw k, zero_vecMul]

/-- For admissible `K`, the matrix `I + K(I − DK)⁻¹D` is invertible, with inverse `I − KD`. -/
theorem isUnit_det_one_add_mul_inv_mul {D : Matrix (Fin p) (Fin m) 𝕜}
    {K : Matrix (Fin m) (Fin p) 𝕜} (hK : K ∈ admissibleFeedback D) :
    IsUnit (1 + K * (1 - D * K)⁻¹ * D).det := by
  have hdet : IsUnit (1 - D * K).det := isUnit_iff_ne_zero.mpr (mem_admissibleFeedback.mp hK)
  have hX : (1 - D * K)⁻¹ - D * K * (1 - D * K)⁻¹ = 1 := by
    have h := mul_nonsing_inv (1 - D * K) hdet
    rwa [Matrix.sub_mul, Matrix.one_mul] at h
  refine isUnit_det_of_left_inverse (B := 1 - K * D) ?_
  calc (1 - K * D) * (1 + K * (1 - D * K)⁻¹ * D)
      = 1 + K * ((1 - D * K)⁻¹ - D * K * (1 - D * K)⁻¹) * D - K * D := by
        simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.one_mul,
          Matrix.mul_one, Matrix.mul_assoc]
        abel
    _ = 1 := by rw [hX, Matrix.mul_one, add_sub_cancel_right]

/-- The controllability matrix of the complexified pair is the complexified controllability
matrix. -/
theorem controllabilityMatrix_map (A : Matrix (Fin n) (Fin n) 𝕜) (B : Matrix (Fin n) (Fin m) 𝕜) :
    controllabilityMatrix (A.map (toComplex 𝕜)) (B.map (toComplex 𝕜)) =
      (controllabilityMatrix A B).map (toComplex 𝕜) := by
  ext i kj
  simp only [controllabilityMatrix, of_apply, Matrix.map_apply, ← Matrix.map_pow,
    ← Matrix.map_mul]

namespace LinearSystem

/-- Controllability (Definition 2.1.1): `rank [B AB ⋯ A^{n−1}B] = n`. -/
def Controllable (S : LinearSystem 𝕜 m n p) : Prop :=
  (controllabilityMatrix S.A S.B).rank = n

/-- Observability (Definition 2.1.1): the dual system `(A*, C*, B*, D*)` is controllable, that
is, `rank [C* A*C* ⋯ (A*)^{n−1}C*] = n`. -/
def Observable (S : LinearSystem 𝕜 m n p) : Prop :=
  S.dual.Controllable

/-- Controllability in kernel form: `0` is the only `w` with `wᵀAᵏB = 0` for all `k`. -/
theorem controllable_iff {S : LinearSystem 𝕜 m n p} :
    S.Controllable ↔ ∀ w : Fin n → 𝕜, (∀ k : ℕ, w ᵥ* (S.A ^ k * S.B) = 0) → w = 0 :=
  rank_controllabilityMatrix_eq_iff

/-- Observability in kernel form: `0` is the only `ξ` with `CAᵏξ = 0` for all `k`. -/
theorem observable_iff {S : LinearSystem 𝕜 m n p} :
    S.Observable ↔ ∀ ξ : Fin n → 𝕜, (∀ k : ℕ, (S.C * S.A ^ k) *ᵥ ξ = 0) → ξ = 0 := by
  have key (w : Fin n → 𝕜) (k : ℕ) :
      w ᵥ* (S.Aᴴ ^ k * S.Cᴴ) = star ((S.C * S.A ^ k) *ᵥ star w) := by
    rw [← conjTranspose_pow, ← conjTranspose_mul, vecMul_conjTranspose]
  rw [Observable, controllable_iff]
  simp only [dual_A, dual_B, key, star_eq_zero]
  constructor
  · intro h ξ hξ
    simpa using h (star ξ) (by simpa using hξ)
  · intro h w hw
    simpa using h (star w) hw

/-- Loop shifting preserves controllability: for admissible `K`,
`A_K = A + B(K(I − DK)⁻¹C)` and `B_K = B(I + K(I − DK)⁻¹D)`. -/
theorem Controllable.loopShift {S : LinearSystem 𝕜 m n p} (h : S.Controllable)
    {K : Matrix (Fin m) (Fin p) 𝕜} (hK : K ∈ admissibleFeedback S.D) :
    (S.loopShift K).Controllable := by
  have hA : (S.loopShift K).A = S.A + S.B * (K * (1 - S.D * K)⁻¹ * S.C) := by
    simp only [loopShift_A, Matrix.mul_assoc]
  have hB : (S.loopShift K).B = S.B * (1 + K * (1 - S.D * K)⁻¹ * S.D) := by
    simp only [loopShift_B, Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
  rw [Controllable, hA, hB]
  exact rank_controllabilityMatrix_add_mul _ (isUnit_det_one_add_mul_inv_mul hK) h

/-- Loop shifting preserves observability: for admissible `K` and `X := (I − DK)⁻¹`,
`A_K* = A* + C*(X*K*B*)` and `C_K* = C*X*`. -/
theorem Observable.loopShift {S : LinearSystem 𝕜 m n p} (h : S.Observable)
    {K : Matrix (Fin m) (Fin p) 𝕜} (hK : K ∈ admissibleFeedback S.D) :
    (S.loopShift K).Observable := by
  have hdet : IsUnit (1 - S.D * K).det := isUnit_iff_ne_zero.mpr (mem_admissibleFeedback.mp hK)
  have hG : IsUnit (det ((1 - S.D * K)⁻¹)ᴴ) := by
    rw [det_conjTranspose]
    exact (isUnit_nonsing_inv_det _ hdet).star
  have hA : (S.loopShift K).dual.A =
      S.dual.A + S.dual.B * (((1 - S.D * K)⁻¹)ᴴ * Kᴴ * S.Bᴴ) := by
    simp only [dual_A, dual_B, loopShift_A, conjTranspose_add, conjTranspose_mul,
      Matrix.mul_assoc]
  have hB : (S.loopShift K).dual.B = S.dual.B * ((1 - S.D * K)⁻¹)ᴴ := by
    simp only [dual_B, loopShift_C, conjTranspose_mul]
  rw [Observable, Controllable, hA, hB]
  exact rank_controllabilityMatrix_add_mul _ hG h

/-- Scaling the output preserves controllability, as it leaves `A` and `B` alone. -/
theorem Controllable.scaleOutput {S : LinearSystem 𝕜 m n p} (h : S.Controllable) (ρ : 𝕜) :
    (S.scaleOutput ρ).Controllable :=
  h

/-- Scaling the output by `ρ ≠ 0` preserves observability: it replaces `C*` by `C*(ρ̄I)`. -/
theorem Observable.scaleOutput {S : LinearSystem 𝕜 m n p} (h : S.Observable) {ρ : 𝕜}
    (hρ : ρ ≠ 0) : (S.scaleOutput ρ).Observable := by
  have hG : IsUnit (det (star ρ • (1 : Matrix (Fin p) (Fin p) 𝕜))) := by
    rw [det_smul, det_one, mul_one]
    exact (isUnit_iff_ne_zero.mpr (star_ne_zero.mpr hρ)).pow _
  have hB : S.dual.B * (star ρ • (1 : Matrix (Fin p) (Fin p) 𝕜)) = (S.scaleOutput ρ).dual.B := by
    simp only [dual_B, scaleOutput_C, conjTranspose_smul, Matrix.mul_smul, Matrix.mul_one]
  have h' := rank_controllabilityMatrix_add_mul (A := S.dual.A) (B := S.dual.B) 0 hG h
  rw [Matrix.mul_zero, add_zero, hB] at h'
  exact h'

/-- Complexification preserves controllability. With `M := [B AB ⋯ A^{n−1}B]`,
`rank(MM*) = rank M = n`, so `det(MM*) ≠ 0`; the complexified `MM*` has the same determinant, so
the complexified `M` has rank `n`. -/
theorem Controllable.complexify {S : LinearSystem 𝕜 m n p} (h : S.Controllable) :
    S.complexify.Controllable := by
  have hdet : (controllabilityMatrix S.A S.B * (controllabilityMatrix S.A S.B)ᴴ).det ≠ 0 := by
    refine det_ne_zero_of_rank_eq ?_
    rw [rank_self_mul_conjTranspose]
    exact h
  have hdet' : ((controllabilityMatrix S.A S.B * (controllabilityMatrix S.A S.B)ᴴ).map
      (toComplex 𝕜)).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero _).mpr hdet
  rw [Controllable, complexify_A, complexify_B, controllabilityMatrix_map,
    ← rank_self_mul_conjTranspose, ← conjTranspose_map _ toComplex_star, ← Matrix.map_mul,
    rank_of_det_ne_zero hdet', Fintype.card_fin]

/-- Complexification preserves observability: the dual of the complexified system is the
complexified dual. -/
theorem Observable.complexify {S : LinearSystem 𝕜 m n p} (h : S.Observable) :
    S.complexify.Observable := by
  have hc : S.dual.complexify.Controllable := Controllable.complexify h
  rw [Observable, Controllable, dual_A, dual_B, complexify_A, complexify_C,
    ← conjTranspose_map _ toComplex_star, ← conjTranspose_map _ toComplex_star]
  exact hc

end LinearSystem

end LureStability
