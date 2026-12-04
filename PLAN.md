# Formalisation plan

Source: Elvijs Sarkans, *Absolute stability and input-to-state stability of Lur'e systems*, PhD thesis, University of Bath (submitted June 2014, corrected October 2014), in [thesis/sarkans-2014-thesis.pdf](thesis/sarkans-2014-thesis.pdf). It has 222 pages and 228 numbered definitions, results and examples. This file uses the thesis's numbering throughout.

## Scope

Part I (discrete time, Chapters 2–6, 87 numbered items) comes first and is planned in detail below. Parts II and III, and proofs of the results the thesis cites, are later blocks. They get detailed stages once Part I is done.

## Ground rules

1. **The repository is the source of truth.** The plan, the Lean statements and proofs, and every issue found in the thesis live here.
2. **Small stages, one pull request each.** A stage should be reviewable in one sitting, roughly 300 lines of Lean at most.
3. **Statements before proofs, without `sorry`.** A headline result first lands as a named `Prop`-valued definition, together with a statement card. A later stage proves a theorem whose type is exactly that definition, so Lean guarantees that what is proved is the approved statement. The statement plays the role of the failing test, and `sorry` never appears in the repository.
4. **Cited results are named hypotheses, never axioms.** A result the thesis cites rather than proves becomes a `Prop`-valued definition, passed as an explicit argument. Every dependent theorem then shows it, and `#print axioms` stays clean.
5. **Deviations are recorded.** Where a Lean statement differs from the thesis, its statement card says so and [Findings in the thesis](#findings-in-the-thesis) explains why.

## What counts as verified

A stage is done when its pull request is merged with all of the following:

- CI is green. It builds the project against the pinned Mathlib with warnings treated as errors, so a `sorry` fails the build.
- CI's axiom audit passes: every declaration in the `LureStability` namespace depends only on `propext`, `Classical.choice` and `Quot.sound`. This catches `sorry`, `native_decide` and home-made axioms, including ones reached through imports.
- CI's kernel re-check passes: `leanchecker` replays every declaration in the `LureStability` modules through Lean's kernel.
- Every Lean file is imported by `LureStability.lean`, so none escapes these checks. CI checks this too.
- For stages that add definitions or headline statements: Elvijs has approved the statement card. A statement card puts the thesis wording next to the Lean statement and lists any deviation.
- From Stage 0.3: the blueprint marks the stage's items as stated or proved.

Machine checking guarantees the proofs. Statement cards are the human check that the Lean statements say what the thesis says.

No sandbox used so far can reach Mathlib's download cache, so GitHub Actions is the build machine. A local build in VS Code with the Lean 4 extension gives an independent second check.

## Architecture

Part I passes through one interface, the conclusion of Lemma 3.2.8. Call it the **certificate** for (A, B, C, D), K and r:

> A_K is Schur stable, and there is a positive semi-definite P such that V(ξ) = ⟨Pξ, ξ⟩ satisfies
> V(x(t+1)) − V(x(t)) ≤ ‖u(t) − K y(t)‖² − r² ‖y(t)‖²
> for every trajectory (u, x, y) of (A, B, C, D) and every t, and ker P ⊆ ker C.

- **Downstream** of the certificate, Proposition 4.2.1, Theorem 5.3.1 and their corollaries are elementary analysis. They are Phases 1–3.
- **Upstream**, transfer functions, H∞ and the bounded real lemma are the hard part. They are Phase 4.

Phase 3 proves the main results from the certificate. Phase 4 then derives the certificate from the thesis's ball condition, which gives the theorems exactly as the thesis states them.

## Conventions

Stage 0.4 confirms these.

- The field F ∈ {ℝ, ℂ} is a type `𝕜` with `[RCLike 𝕜]`.
- Vectors live in `EuclideanSpace 𝕜 (Fin n)`. Matrices are `Matrix (Fin p) (Fin m) 𝕜` with the L² operator norm (Mathlib's scoped `Matrix.Norms.L2Operator` instances).
- Signals are sequences `ℕ → E`.
- Every declaration lives in the `LureStability` namespace, which is what the axiom audit covers.
- No module's name extends another's (`Foo/Basic.lean`, not `Foo.lean` next to `Foo/`), because the kernel re-check must run on one module at a time.
- A matrix is Schur stable when its spectral radius over ℂ is less than 1. Stage 1.2 proves this equivalent to ‖Aᵗ‖ ≤ c·aᵗ for some c > 0 and a < 1.
- Feedback matrices in a ball B_C(K, r) are complex, for real systems too (Finding F1).
- For stabilisable and detectable systems, S_C(G) = {K ∈ A_C(D) : A_K is Schur stable}. This agrees with Definition 3.2.1 by Lemma 3.2.2.

## Named hypotheses

| Name | Thesis | Used by | Plan |
|---|---|---|---|
| `BoundedRealLemma` | Lemmas 2.2.3 and 2.2.4, citing Wimmer [62, Thm 5.3] and Haddad–Bernstein [22, Lemma 3.1] | Lemmas 2.2.5, 2.2.6, 3.2.8, 3.2.9 and everything after them | Stated over ℂ in dissipation-inequality form; the real case is derived in Stage 4.4. A proof is a later block. |
| `PositiveRealLemma` | Lemma 2.2.8, citing [28] | Lemmas 2.2.9 and 3.2.13, which nothing later uses | Optional. |
| `StableIffStabilisableDetectableHInf` | Lemma 3.2.2, citing [42, Thm 2] | Only the match between our S_C and Definition 3.2.1 | A proof is a later block. |

Two further cited results are planned as theorems rather than hypotheses:

- Lemma 5.5.2 cites Hinrichsen–Pritchard [25, Thm 2.3.28] for "ℓ² gain = ‖G‖_H∞". Only "≤" is needed, and Stage 4.8 proves it with Parseval's theorem.
- Proposition 3.2.15 cites [27, Prop 2.1] for the complex stability radius. Stage 5.4 proves it with the determinant identity from Stage 4.2.

## Part I stages

Each row is one pull request. Every stage produces the standard artefacts listed under [What counts as verified](#what-counts-as-verified); extra artefacts are noted in the row.

### Phase 0: Scaffolding

| Stage | Content | Status |
|---|---|---|
| 0.1 | Lean project pinned to a Mathlib release; CI workflow running `lake build`; a stub module. | done |
| 0.2 | CI gates: warnings fail the build; axiom audit; kernel re-check with `leanchecker`; every file imported. Extra artefact: deliberately bad commits (one with `sorry`, one with a home-made axiom) fail CI and are then reverted. | done |
| 0.3 | Blueprint skeleton: the 87 Part I items and their dependencies. Extra artefact: a dependency graph that Elvijs checks against the thesis. | todo |
| 0.4 | Conventions module, with a statement card for the conventions above. | todo |

### Phase 1: Linear systems, time domain only

| Stage | Content | Status |
|---|---|---|
| 1.1 | Definitions 2.1.1–2.1.2, 4.1.1 and 5.2.1: systems, behaviours and Lur'e behaviours; the solution formula x(t) = Aᵗ x(0) + Σ_{s<t} A^{t−1−s} B u(s). | todo |
| 1.2 | Schur stability ⇔ ‖Aᵗ‖ ≤ c·aᵗ, via Gelfand's formula. | todo |
| 1.3 | Lemma 3.2.3, assuming Schur stability of A directly. | todo |
| 1.4 | Discrete Lyapunov equation: A Schur stable ⇒ there is Q > 0 with A\*QA − Q = −I. | todo |
| 1.5 | Stabilisability and detectability; Lemma 2.3.1. | todo |
| 1.6 | Lemma 2.2.1. | todo |
| 1.7 | Definition 3.1.1; Lemma 3.1.2; the matrices (3.1.3); Lemma 3.1.4 (a) and (c); Lemma 3.1.5. Lemma 3.1.4 (c) is proved directly from the feedback definitions, without the Hautus test. | todo |
| 1.8 | Definition 2.4.1 and Lemma 2.4.2. | todo |

### Phase 2: Comparison functions and ISS

| Stage | Content | Status |
|---|---|---|
| 2.1 | Classes K, K∞ and KL; Lemmas 5.1.1–5.1.5. | todo |
| 2.2 | Lemma 5.1.6. | todo |
| 2.3 | Lemmas 5.1.7–5.1.9. | todo |
| 2.4 | Definition 5.1.10; Lemmas 5.1.11–5.1.12. | todo |
| 2.5 | Lemma 4.3.1; Lemmas 5.1.13–5.1.14. | todo |
| 2.6 | Definitions 5.2.2–5.2.3; Proposition 5.2.4. | todo |

### Phase 3: Main results from the certificate

| Stage | Content | Status |
|---|---|---|
| 3.1 | Definition 4.1.2; statements of Proposition 4.2.1 and Theorem 5.3.1 as `Prop`-valued definitions, with the certificate in place of the ball condition. | todo |
| 3.2 | Proposition 4.2.1 (a). | todo |
| 3.3 | Proposition 4.2.1 (b). | todo |
| 3.4 | Proposition 4.2.1 (c). | todo |
| 3.5 | Theorem 5.3.1, step 1: estimate (5.3.4) for V. | todo |
| 3.6 | Theorem 5.3.1, step 2: construction of W and its estimate. | todo |
| 3.7 | Theorem 5.3.1, step 3: V + W is an ISS-Lyapunov function. | todo |
| 3.8 | Examples 4.2.3 and 5.3.3 as negative tests. Extra artefact: proofs that each conclusion fails exactly when the dropped hypothesis fails. | todo |

### Phase 4: Frequency-domain bridge

| Stage | Content | Status |
|---|---|---|
| 4.1 | Transfer functions; Definition 2.2.2, as the H∞ norm of the transfer function for Schur stable A; Definition 3.2.1 in state-space form; Lemma 3.1.3; Lemma 3.1.4 (b). | todo |
| 4.2 | Lemma 3.2.4; the identity det(zI − A_M) · det(I − DM) = det(zI − A) · det(I − G(z)M). | todo |
| 4.3 | Lemma 3.2.5; Corollary 3.2.6; Lemma 3.2.7, via the identity from 4.2. | todo |
| 4.4 | `BoundedRealLemma` over ℂ; the real case derived from it (Finding F3). | todo |
| 4.5 | Lemmas 2.2.5, 2.2.6, 3.2.8 and 3.2.9. | todo |
| 4.6 | Proposition 4.2.1, Theorem 5.3.1 and Proposition 5.3.5 as stated in the thesis, with the correction from Finding F2; Corollaries 4.2.2, 4.2.5, 5.3.2 and 5.3.4; Examples 4.2.6–4.2.8. | todo |
| 4.7 | Lemma 4.2.4, via the maximum modulus principle. | todo |
| 4.8 | Lemma 5.5.2, with ℓ² gain ≤ ‖G‖_H∞ via Parseval; Definition 5.5.1; Proposition 5.5.3; Corollaries 5.5.4–5.5.5. | todo |

### Phase 5: Positive-real side

| Stage | Content | Status |
|---|---|---|
| 5.1 | Definition 2.2.7; Lemma 2.2.10; Lemma 3.2.10; Corollary 3.2.11; Proposition 3.2.12. | todo |
| 5.2 | Proposition 4.2.9; Proposition 4.3.2 (circle criterion). | todo |
| 5.3 | Proposition 5.4.1; Corollaries 5.4.2–5.4.3. | todo |
| 5.4 | Definition 3.2.14; Proposition 3.2.15; Corollaries 3.2.16–3.2.17; Lemmas 3.2.18–3.2.19. | todo |

Optional, because nothing later in the thesis uses them: Lemmas 2.2.8, 2.2.9 and 3.2.13 (through `PositiveRealLemma`) and the rest of Appendix A.1.

## Later blocks

- **Cited results.** Prove Lemma 3.2.2, then the bounded real lemma: first with strict inequality, then Wimmer's non-strict version for stabilisable and detectable systems. The non-strict version is research-level.
- **Part II** (Chapters 7–10, Appendices C–D, Proposition 5.1.15). Carathéodory and maximal solutions (Appendix D); the chain rule for absolutely continuous functions (Lemma 7.2.4); the continuous-time Lyapunov equation and bounded real lemma (proved in Appendix C); Proposition 8.2.1; Theorem 9.2.1; Corollaries 9.3.2–9.3.3.
- **Part III** (Chapters 11–13). Polynomial matrices (row reduced, unimodular, coprime); the Z-transform; realisation theory (Theorems 11.3.3, 11.4.5 and 11.4.8); then Propositions 12.1.7 and 12.1.10 and Theorem 12.1.13.

## Findings in the thesis

**F1. Real systems and complex feedback balls.** Definitions 3.1.1 and 3.2.1 take K ∈ F^{m×p}, but B_C(K, r) is a ball in ℂ^{m×p}. For F = ℝ the ball condition B_C(K, r) ⊆ S_C(G) can never hold as written, because the ball contains non-real matrices. The proofs of Lemmas 3.2.5 and 3.2.7 already work in ℂ^{m×p}, and Part II's Definition 7.6.1 uses ℂ^{m×p}. Resolution: define A_C and S_C over ℂ for both fields.

**F2. Hypotheses of Proposition 5.3.5.** The proposition assumes a stabilisable and detectable system. The sentence introducing it and its proof, which uses Lemma 3.2.9, need a controllable and observable one. Resolution: state it for controllable and observable systems, which is how Theorem 12.1.13 uses it. Whether the stated version holds is open.

**F3. Bounded real lemma over ℝ.** Lemma 2.2.3 extends Wimmer's complex result to ℝ "by inspection". In dissipation-inequality form the real case follows from the complex one. Apply the complex result to the complexified system and take Re P: for real ξ, ⟨Pξ, ξ⟩ = ⟨(Re P)ξ, ξ⟩. Real L and W then come from factoring the negative semi-definite real matrix of the bounded real equations. Resolution: Stage 4.4 proves this.

**F4. Typo in the proof of Theorem 5.3.1.** In (5.3.8) the left-hand side should read α₁(a s₁ + s₂), not α(a s₁ + s₂).

## Workflow

- One branch per stage, named `stage/<id>-<slug>`. Commits follow Conventional Commits.
- Pull request titles read `Stage <id>: <summary>`. The description lists the thesis references, the verification checklist and any statement cards.
- Elvijs reviews and merges. Each stage's pull request also updates that stage's status in this file.
