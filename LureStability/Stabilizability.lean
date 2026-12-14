module

public import LureStability.LinearSystem

/-!
# Stabilizability and detectability

The last two notions of Definition 2.1.1 (p. 19). A system `(A, B, C, D)` is stabilizable if some
`K` makes `A + BK` Schur stable, and detectable if its dual `(A*, C*, B*, D*)` is stabilizable.
Proofs use detectability in its output injection form: some `H` makes `A + HC` Schur stable
(`detectable_iff`). The two forms agree because the spectrum of `M*` is the complex conjugate of
the spectrum of `M` (`schurStable_conjTranspose_iff`).
-/

@[expose] public section

open Matrix

namespace LureStability

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The embedding of `𝕜` in `ℂ` commutes with conjugation. -/
theorem toComplex_star (z : 𝕜) : toComplex 𝕜 (star z) = star (toComplex 𝕜 z) := by
  apply Complex.ext <;> simp

/-- `M*` is Schur stable exactly when `M` is: `σ(M*)` is the complex conjugate of `σ(M)`. -/
theorem schurStable_conjTranspose_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) 𝕜} :
    SchurStable Mᴴ ↔ SchurStable M := by
  have hmap : Mᴴ.map (toComplex 𝕜) = star (M.map (toComplex 𝕜)) := by
    rw [conjTranspose_map _ toComplex_star, star_eq_conjTranspose]
  rw [schurStable_iff, schurStable_iff, hmap, spectrum.map_star]
  constructor
  · intro h z hz
    simpa using h (star z) (by simpa using hz)
  · intro h z hz
    simpa using h (star z) (Set.mem_star.mp hz)

namespace LinearSystem

variable {m n p : ℕ}

/-- Stabilizability (Definition 2.1.1): some `K ∈ 𝕜^{m×n}` makes `A + BK` Schur stable. -/
def Stabilizable (S : LinearSystem 𝕜 m n p) : Prop :=
  ∃ K : Matrix (Fin m) (Fin n) 𝕜, SchurStable (S.A + S.B * K)

/-- The dual system `(A*, C*, B*, D*)`. -/
@[simps]
def dual (S : LinearSystem 𝕜 m n p) : LinearSystem 𝕜 p n m where
  A := S.Aᴴ
  B := S.Cᴴ
  C := S.Bᴴ
  D := S.Dᴴ

/-- Detectability (Definition 2.1.1): the dual system `(A*, C*, B*, D*)` is stabilizable. -/
def Detectable (S : LinearSystem 𝕜 m n p) : Prop :=
  S.dual.Stabilizable

/-- Detectability by output injection: a system is detectable exactly when some `H ∈ 𝕜^{n×p}`
makes `A + HC` Schur stable. -/
theorem detectable_iff {S : LinearSystem 𝕜 m n p} :
    S.Detectable ↔ ∃ H : Matrix (Fin n) (Fin p) 𝕜, SchurStable (S.A + H * S.C) := by
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨Kᴴ, schurStable_conjTranspose_iff.mp ?_⟩
    simpa [conjTranspose_add, conjTranspose_mul] using hK
  · rintro ⟨H, hH⟩
    refine ⟨Hᴴ, ?_⟩
    simpa [conjTranspose_add, conjTranspose_mul] using schurStable_conjTranspose_iff.mpr hH

end LinearSystem

end LureStability
