module

public import LureStability.Conventions

/-!
# Linear systems and their behaviours

Definition 2.1.1 (linear systems), Definition 2.1.2 (their behaviours), Definition 4.1.1 (Lur'e
systems and their behaviours) and Definition 5.2.1 (behaviours with disturbances), with the
variation-of-constants formula for the state of a trajectory.

Vectors live in `EuclideanSpace 𝕜 (Fin k)` and matrices act on them through
`Matrix.toEuclideanLin`, as `LureStability.Conventions` explains. The rest of Definition 2.1.1
(transfer functions, controllability, observability, stabilisability and detectability) comes in
later stages.
-/

@[expose] public section

open Matrix

namespace LureStability

variable {𝕜 : Type*} [RCLike 𝕜] {m n p : ℕ}

/-- Definition 2.1.1: a linear system `(A, B, C, D) ∈ Σ(m, n, p; 𝕜)`, with `m` inputs, `n` states
and `p` outputs. -/
structure LinearSystem (𝕜 : Type*) [RCLike 𝕜] (m n p : ℕ) where
  /-- The state matrix, in `𝕜^{n×n}`. -/
  A : Matrix (Fin n) (Fin n) 𝕜
  /-- The input matrix, in `𝕜^{n×m}`. -/
  B : Matrix (Fin n) (Fin m) 𝕜
  /-- The output matrix, in `𝕜^{p×n}`. -/
  C : Matrix (Fin p) (Fin n) 𝕜
  /-- The feedthrough matrix, in `𝕜^{p×m}`. -/
  D : Matrix (Fin p) (Fin m) 𝕜

namespace LinearSystem

/-- Definition 2.1.2: the behaviour `𝔅(A, B, C, D)`, the trajectories `(u, x, y)` with
`x(t + 1) = A x(t) + B u(t)` and `y(t) = C x(t) + D u(t)` for all `t`. -/
def behaviour (S : LinearSystem 𝕜 m n p) :
    Set ((ℕ → EuclideanSpace 𝕜 (Fin m)) × (ℕ → EuclideanSpace 𝕜 (Fin n)) ×
      (ℕ → EuclideanSpace 𝕜 (Fin p))) :=
  {w | ∀ t, w.2.1 (t + 1) = toEuclideanLin S.A (w.2.1 t) + toEuclideanLin S.B (w.1 t) ∧
    w.2.2 t = toEuclideanLin S.C (w.2.1 t) + toEuclideanLin S.D (w.1 t)}

@[simp] theorem mem_behaviour {S : LinearSystem 𝕜 m n p} {u : ℕ → EuclideanSpace 𝕜 (Fin m)}
    {x : ℕ → EuclideanSpace 𝕜 (Fin n)} {y : ℕ → EuclideanSpace 𝕜 (Fin p)} :
    (u, x, y) ∈ S.behaviour ↔ ∀ t,
      x (t + 1) = toEuclideanLin S.A (x t) + toEuclideanLin S.B (u t) ∧
      y t = toEuclideanLin S.C (x t) + toEuclideanLin S.D (u t) :=
  Iff.rfl

/-- Every input `u` and initial state `ξ` determine exactly one trajectory `(u, x, y)` with
`x(0) = ξ`. -/
theorem existsUnique_trajectory (S : LinearSystem 𝕜 m n p) (u : ℕ → EuclideanSpace 𝕜 (Fin m))
    (ξ : EuclideanSpace 𝕜 (Fin n)) :
    ∃! w : (ℕ → EuclideanSpace 𝕜 (Fin n)) × (ℕ → EuclideanSpace 𝕜 (Fin p)),
      (u, w.1, w.2) ∈ S.behaviour ∧ w.1 0 = ξ := by
  let x : ℕ → EuclideanSpace 𝕜 (Fin n) := fun t ↦
    Nat.rec ξ (fun s xs ↦ toEuclideanLin S.A xs + toEuclideanLin S.B (u s)) t
  refine ⟨(x, fun t ↦ toEuclideanLin S.C (x t) + toEuclideanLin S.D (u t)),
    ⟨mem_behaviour.mpr fun t ↦ ⟨rfl, rfl⟩, rfl⟩, ?_⟩
  rintro ⟨x', y'⟩ ⟨h, h0⟩
  dsimp only at h h0 ⊢
  have hx : ∀ t, x' t = x t := by
    intro t
    induction t with
    | zero => exact h0
    | succ t ih => rw [(mem_behaviour.mp h t).1, ih]
  refine Prod.ext (funext hx) (funext fun t ↦ ?_)
  dsimp only
  rw [(mem_behaviour.mp h t).2, hx t]

/-- Definition 4.1.1: the behaviour `𝔅(A, B, C, D, f)` of the Lur'e system `(A, B, C, D, f)`, the
pairs `(x, y)` with `(f ∘ y, x, y) ∈ 𝔅(A, B, C, D)`. -/
def lureBehaviour (S : LinearSystem 𝕜 m n p)
    (f : EuclideanSpace 𝕜 (Fin p) → EuclideanSpace 𝕜 (Fin m)) :
    Set ((ℕ → EuclideanSpace 𝕜 (Fin n)) × (ℕ → EuclideanSpace 𝕜 (Fin p))) :=
  {w | (f ∘ w.2, w.1, w.2) ∈ S.behaviour}

/-- The trajectories of a Lur'e system satisfy (4.1.1). -/
@[simp] theorem mem_lureBehaviour {S : LinearSystem 𝕜 m n p}
    {f : EuclideanSpace 𝕜 (Fin p) → EuclideanSpace 𝕜 (Fin m)}
    {x : ℕ → EuclideanSpace 𝕜 (Fin n)} {y : ℕ → EuclideanSpace 𝕜 (Fin p)} :
    (x, y) ∈ S.lureBehaviour f ↔ ∀ t,
      x (t + 1) = toEuclideanLin S.A (x t) + toEuclideanLin S.B (f (y t)) ∧
      y t = toEuclideanLin S.C (x t) + toEuclideanLin S.D (f (y t)) :=
  Iff.rfl

/-- Definition 5.2.1: the behaviour with disturbances `𝔅_d(A, B, C, D, f)`, the triples
`(d, x, y)` with `(f ∘ y + d, x, y) ∈ 𝔅(A, B, C, D)`. -/
def disturbedBehaviour (S : LinearSystem 𝕜 m n p)
    (f : EuclideanSpace 𝕜 (Fin p) → EuclideanSpace 𝕜 (Fin m)) :
    Set ((ℕ → EuclideanSpace 𝕜 (Fin m)) × (ℕ → EuclideanSpace 𝕜 (Fin n)) ×
      (ℕ → EuclideanSpace 𝕜 (Fin p))) :=
  {w | (f ∘ w.2.2 + w.1, w.2.1, w.2.2) ∈ S.behaviour}

@[simp] theorem mem_disturbedBehaviour {S : LinearSystem 𝕜 m n p}
    {f : EuclideanSpace 𝕜 (Fin p) → EuclideanSpace 𝕜 (Fin m)} {d : ℕ → EuclideanSpace 𝕜 (Fin m)}
    {x : ℕ → EuclideanSpace 𝕜 (Fin n)} {y : ℕ → EuclideanSpace 𝕜 (Fin p)} :
    (d, x, y) ∈ S.disturbedBehaviour f ↔ ∀ t,
      x (t + 1) = toEuclideanLin S.A (x t) + toEuclideanLin S.B (f (y t) + d t) ∧
      y t = toEuclideanLin S.C (x t) + toEuclideanLin S.D (f (y t) + d t) :=
  Iff.rfl

/-- The variation-of-constants formula: along a trajectory,
`x(t) = Aᵗ x(0) + ∑_{s < t} A^{t-1-s} B u(s)`. -/
theorem state_eq {S : LinearSystem 𝕜 m n p} {u : ℕ → EuclideanSpace 𝕜 (Fin m)}
    {x : ℕ → EuclideanSpace 𝕜 (Fin n)} {y : ℕ → EuclideanSpace 𝕜 (Fin p)}
    (h : (u, x, y) ∈ S.behaviour) :
    ∀ t, x t = toEuclideanLin (S.A ^ t) (x 0) +
      ∑ s ∈ Finset.range t, toEuclideanLin (S.A ^ (t - 1 - s) * S.B) (u s)
  | 0 => by simp
  | t + 1 => by
    have shift : ∀ s ∈ Finset.range t,
        toEuclideanLin S.A (toEuclideanLin (S.A ^ (t - 1 - s) * S.B) (u s)) =
          toEuclideanLin (S.A ^ (t + 1 - 1 - s) * S.B) (u s) := by
      intro s hs
      have hts : t + 1 - 1 - s = t - 1 - s + 1 := by
        have := Finset.mem_range.mp hs
        omega
      rw [hts, pow_succ', Matrix.mul_assoc]
      simp only [toLpLin_mul_same, LinearMap.comp_apply]
    rw [(mem_behaviour.mp h t).1, state_eq h t, map_add, map_sum, Finset.sum_congr rfl shift,
      Finset.sum_range_succ, pow_succ', toLpLin_mul_same, LinearMap.comp_apply]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mul, add_assoc]

end LinearSystem

end LureStability
