module

public import LureStability.BallCondition
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Matrix.Hermitian

/-!
# The bounded real lemma

Lemma 2.2.3 is cited: Wimmer [62, Theorem 5.3] proves it over `ℂ`, and the thesis extends it to
`ℝ` "by inspection". Here it is the named hypothesis `BoundedRealLemma`, over `ℂ` and in
dissipation-inequality form. A stabilizable and detectable complex system with `‖G‖_H∞ ≤ 1` and
`‖G(z₀)‖ < 1` for some `|z₀| = 1` has a positive semi-definite `P` with
`⟨P(Aξ + Bu), Aξ + Bu⟩ − ⟨Pξ, ξ⟩ ≤ ‖u‖² − ‖Cξ + Du‖²` for all `ξ` and `u`
(`LinearSystem.IsDissipative`). The bounded real equations of Lemma 2.2.3 give this inequality
with slack `‖Lξ + Wu‖²`, as in the thesis's proof of Lemma 2.2.5.

Finding F3: the case `𝕜 = ℝ` follows from the complex one
(`BoundedRealLemma.exists_posSemidef_isDissipative`). Apply the hypothesis to the complexified
system, and map its `P` back to `𝕜` entrywise by `fromComplex 𝕜 c := Re c + (Im c) I`. This is the
real part for `𝕜 = ℝ` and the identity for `𝕜 = ℂ`. For `ξ ∈ 𝕜ⁿ` the quadratic forms agree:
`Re ⟨P̃ξ, ξ⟩ = Re ⟨P ξ̃, ξ̃⟩`, where `ξ̃ ∈ ℂⁿ` is the image of `ξ` (`re_inner_map_fromComplex`). The
key identity is `Re (a · fromComplex c) = Re (a c)` for `a ∈ 𝕜` and `c ∈ ℂ`
(`re_mul_fromComplex`).
-/

@[expose] public section

open Matrix RCLike
open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator ENNReal

namespace LureStability

variable {𝕜 : Type*} [RCLike 𝕜] {m n p : ℕ}

namespace LinearSystem

/-- `V(ξ) := ⟨Pξ, ξ⟩` is a storage function of `(A, B, C, D)` for the supply rate `‖u‖² − ‖y‖²`:
`V(Aξ + Bu) − V(ξ) ≤ ‖u‖² − ‖Cξ + Du‖²` for all `ξ` and `u`. -/
def IsDissipative (S : LinearSystem 𝕜 m n p) (P : Matrix (Fin n) (Fin n) 𝕜) : Prop :=
  ∀ ξ u, re ⟪toEuclideanLin S.A ξ + toEuclideanLin S.B u,
      toEuclideanLin P (toEuclideanLin S.A ξ + toEuclideanLin S.B u)⟫_𝕜 -
    re ⟪ξ, toEuclideanLin P ξ⟫_𝕜 ≤
      ‖u‖ ^ 2 - ‖toEuclideanLin S.C ξ + toEuclideanLin S.D u‖ ^ 2

theorem complexify_A (S : LinearSystem 𝕜 m n p) : S.complexify.A = S.A.map (toComplex 𝕜) := rfl

theorem complexify_B (S : LinearSystem 𝕜 m n p) : S.complexify.B = S.B.map (toComplex 𝕜) := rfl

theorem complexify_C (S : LinearSystem 𝕜 m n p) : S.complexify.C = S.C.map (toComplex 𝕜) := rfl

theorem complexify_D (S : LinearSystem 𝕜 m n p) : S.complexify.D = S.D.map (toComplex 𝕜) := rfl

end LinearSystem

/-- Lemma 2.2.3 over `ℂ` (Wimmer [62, Theorem 5.3]), in dissipation-inequality form. A
stabilizable and detectable complex system with `‖G‖_H∞ ≤ 1` and `‖G(z₀)‖ < 1` for some
`|z₀| = 1` has a positive semi-definite `P` with `V(Aξ + Bu) − V(ξ) ≤ ‖u‖² − ‖Cξ + Du‖²`. This is
a named hypothesis; it is not proved here. -/
def BoundedRealLemma : Prop :=
  ∀ ⦃m n p : ℕ⦄ (S : LinearSystem ℂ m n p), S.Stabilizable → S.Detectable →
    hInfNorm S.transferFunction ≤ 1 → (∃ z₀ : ℂ, ‖z₀‖ = 1 ∧ ‖S.transferFunction z₀‖ < 1) →
    ∃ P : Matrix (Fin n) (Fin n) ℂ, P.PosSemidef ∧ S.IsDissipative P

/-- The map `ℂ → 𝕜`, `c ↦ Re c + (Im c) I`: the real part for `𝕜 = ℝ`, and the identity for
`𝕜 = ℂ`. -/
noncomputable def fromComplex (𝕜 : Type*) [RCLike 𝕜] (c : ℂ) : 𝕜 :=
  (c.re : 𝕜) + (c.im : 𝕜) * I

/-- `Re (a · fromComplex c) = Re (a c)` for `a ∈ 𝕜` and `c ∈ ℂ`. For `𝕜 = ℝ` both sides are
`a Re c`. -/
theorem re_mul_fromComplex (a : 𝕜) (c : ℂ) :
    re (a * fromComplex 𝕜 c) = (toComplex 𝕜 a * c).re := by
  have hI : im a * im (I : 𝕜) = im a := mul_im_I_ax a
  have h1 : re (a * fromComplex 𝕜 c) = re a * c.re - im a * c.im * im (I : 𝕜) := by
    rw [fromComplex, mul_add, map_add, mul_re, mul_re, ofReal_re, ofReal_im, mul_re, mul_im,
      ofReal_re, ofReal_im, I_re]
    ring
  have h2 : (toComplex 𝕜 a * c).re = re a * c.re - im a * c.im := by
    rw [toComplex_apply, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [h1, h2]
  linear_combination (-c.im) * hI

/-- `fromComplex` commutes with conjugation. -/
theorem fromComplex_star (c : ℂ) : fromComplex 𝕜 (star c) = star (fromComplex 𝕜 c) := by
  simp only [fromComplex, star_add, star_mul', RCLike.star_def, conj_ofReal, conj_I,
    Complex.conj_re, Complex.conj_im, ofReal_neg]
  ring

/-- The image of `ξ ∈ 𝕜ⁿ` in `ℂⁿ`. -/
noncomputable def toComplexVec (ξ : EuclideanSpace 𝕜 (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (toComplex 𝕜 ∘ WithLp.ofLp ξ)

theorem toComplexVec_apply (ξ : EuclideanSpace 𝕜 (Fin n)) (i : Fin n) :
    toComplexVec ξ i = toComplex 𝕜 (ξ i) :=
  rfl

theorem norm_toComplexVec (ξ : EuclideanSpace 𝕜 (Fin n)) : ‖toComplexVec ξ‖ = ‖ξ‖ := by
  simp [toComplexVec, EuclideanSpace.norm_eq]

theorem toComplexVec_add (ξ η : EuclideanSpace 𝕜 (Fin n)) :
    toComplexVec (ξ + η) = toComplexVec ξ + toComplexVec η := by
  ext i
  simp [toComplexVec]

theorem toComplexVec_toEuclideanLin (M : Matrix (Fin p) (Fin m) 𝕜)
    (ξ : EuclideanSpace 𝕜 (Fin m)) :
    toComplexVec (toEuclideanLin M ξ) = toEuclideanLin (M.map (toComplex 𝕜)) (toComplexVec ξ) := by
  ext i
  simp [toComplexVec, toLpLin_apply, ← RingHom.map_mulVec]

/-- `⟪x, My⟫ = ∑ᵢ (∑ⱼ Mᵢⱼ yⱼ) conj(xᵢ)`. -/
theorem inner_toEuclideanLin_eq_sum (M : Matrix (Fin n) (Fin n) 𝕜)
    (x y : EuclideanSpace 𝕜 (Fin n)) :
    ⟪x, toEuclideanLin M y⟫_𝕜 = ∑ i, (∑ j, M i j * y j) * star (x i) :=
  rfl

/-- For `ξ ∈ 𝕜ⁿ`, the quadratic forms of `P̃ := P.map (fromComplex 𝕜)` and of `P` agree:
`Re ⟨P̃ξ, ξ⟩ = Re ⟨P ξ̃, ξ̃⟩`. -/
theorem re_inner_map_fromComplex (P : Matrix (Fin n) (Fin n) ℂ) (ξ : EuclideanSpace 𝕜 (Fin n)) :
    re ⟪ξ, toEuclideanLin (P.map (fromComplex 𝕜)) ξ⟫_𝕜 =
      re ⟪toComplexVec ξ, toEuclideanLin P (toComplexVec ξ)⟫_ℂ := by
  rw [inner_toEuclideanLin_eq_sum, inner_toEuclideanLin_eq_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_mul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have key : toComplex 𝕜 (star (ξ i) * ξ j) * P i j =
      P i j * toComplex 𝕜 (ξ j) * star (toComplex 𝕜 (ξ i)) := by
    rw [map_mul, toComplex_star]
    ring
  rw [Matrix.map_apply, show fromComplex 𝕜 (P i j) * ξ j * star (ξ i) =
      star (ξ i) * ξ j * fromComplex 𝕜 (P i j) by ring, re_mul_fromComplex, key,
    toComplexVec_apply, toComplexVec_apply, RCLike.re_to_complex]

/-- `P.map (fromComplex 𝕜)` is positive semi-definite when `P` is. -/
theorem posSemidef_map_fromComplex {P : Matrix (Fin n) (Fin n) ℂ} (hP : P.PosSemidef) :
    (P.map (fromComplex 𝕜)).PosSemidef := by
  rw [← isPositive_toEuclideanLin_iff]
  refine ⟨isSymmetric_toEuclideanLin_iff.mpr ?_, fun ξ ↦ ?_⟩
  · rw [IsHermitian, ← conjTranspose_map _ fun c ↦ fromComplex_star c, hP.isHermitian.eq]
  · rw [inner_re_symm, re_inner_map_fromComplex]
    exact (isPositive_toEuclideanLin_iff.mpr hP).re_inner_nonneg_right _

/-- Schur stability does not change under complexification. -/
theorem schurStable_map_toComplex {A : Matrix (Fin n) (Fin n) 𝕜} :
    SchurStable (A.map (toComplex 𝕜)) ↔ SchurStable A := by
  simp [SchurStable, toComplex_complex]

namespace LinearSystem

theorem Stabilizable.complexify {S : LinearSystem 𝕜 m n p} (h : S.Stabilizable) :
    S.complexify.Stabilizable := by
  obtain ⟨K, hK⟩ := h
  refine ⟨K.map (toComplex 𝕜), ?_⟩
  have hmap : (S.A + S.B * K).map (toComplex 𝕜) =
      S.complexify.A + S.complexify.B * K.map (toComplex 𝕜) := by
    rw [Matrix.map_add _ (map_add (toComplex 𝕜)), Matrix.map_mul]
    rfl
  rw [← hmap, schurStable_map_toComplex]
  exact hK

theorem Detectable.complexify {S : LinearSystem 𝕜 m n p} (h : S.Detectable) :
    S.complexify.Detectable := by
  obtain ⟨H, hH⟩ := detectable_iff.mp h
  refine detectable_iff.mpr ⟨H.map (toComplex 𝕜), ?_⟩
  have hmap : (S.A + H * S.C).map (toComplex 𝕜) =
      S.complexify.A + H.map (toComplex 𝕜) * S.complexify.C := by
    rw [Matrix.map_add _ (map_add (toComplex 𝕜)), Matrix.map_mul]
    rfl
  rw [← hmap, schurStable_map_toComplex]
  exact hH

/-- A storage function of the complexified system gives one of the system itself. -/
theorem IsDissipative.map_fromComplex {S : LinearSystem 𝕜 m n p}
    {P : Matrix (Fin n) (Fin n) ℂ} (h : S.complexify.IsDissipative P) :
    S.IsDissipative (P.map (fromComplex 𝕜)) := by
  intro ξ u
  have h' := h (toComplexVec ξ) (toComplexVec u)
  rw [re_inner_map_fromComplex, re_inner_map_fromComplex, ← norm_toComplexVec u,
    ← norm_toComplexVec (toEuclideanLin S.C ξ + toEuclideanLin S.D u), toComplexVec_add,
    toComplexVec_add, toComplexVec_toEuclideanLin, toComplexVec_toEuclideanLin,
    toComplexVec_toEuclideanLin, toComplexVec_toEuclideanLin]
  exact h'

end LinearSystem

/-- Finding F3: the bounded real lemma over any `𝕜`, from `BoundedRealLemma` over `ℂ`. A
stabilizable and detectable system with `‖G‖_H∞ ≤ 1` and `‖G(z₀)‖ < 1` for some `|z₀| = 1` has
a positive semi-definite `P` over `𝕜` with `V(Aξ + Bu) − V(ξ) ≤ ‖u‖² − ‖Cξ + Du‖²`. -/
theorem BoundedRealLemma.exists_posSemidef_isDissipative (hBRL : BoundedRealLemma)
    (S : LinearSystem 𝕜 m n p) (hS : S.Stabilizable) (hD : S.Detectable)
    (hG : hInfNorm S.complexify.transferFunction ≤ 1)
    (hz₀ : ∃ z₀ : ℂ, ‖z₀‖ = 1 ∧ ‖S.complexify.transferFunction z₀‖ < 1) :
    ∃ P : Matrix (Fin n) (Fin n) 𝕜, P.PosSemidef ∧ S.IsDissipative P := by
  obtain ⟨P, hP, hdiss⟩ := hBRL S.complexify hS.complexify hD.complexify hG hz₀
  exact ⟨P.map (fromComplex 𝕜), posSemidef_map_fromComplex hP, hdiss.map_fromComplex⟩

end LureStability
