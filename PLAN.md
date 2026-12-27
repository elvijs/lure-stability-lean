# Formalisation plan

Source: Elvijs Sarkans, *Absolute stability and input-to-state stability of Lur'e systems*, PhD thesis, University of Bath (submitted June 2014, corrected October 2014), in [thesis/sarkans-2014-thesis.pdf](thesis/sarkans-2014-thesis.pdf). It has 222 pages. This file uses the thesis's numbering throughout.

## Scope

Part I (discrete time, Chapters 2–6) comes first and is planned in detail below. It has 84 numbered items, all in Chapters 2–5, and its proofs also use Lemmas A.1.1–A.1.3 of Appendix A.1. The [blueprint](blueprint/) lists them with their dependencies. Parts II and III, and proofs of the results the thesis cites, are later blocks. They get detailed stages once Part I is done.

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
- CI builds the blueprint without warnings, checks that its entries carry the thesis's numbers, and checks that every Lean name it cites exists.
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

`LureStability/Conventions.lean` implements those that need code.

- The field F ∈ {ℝ, ℂ} is a type `𝕜` with `[RCLike 𝕜]`.
- Vectors live in `EuclideanSpace 𝕜 (Fin n)`. Matrices are `Matrix (Fin p) (Fin m) 𝕜`, act on vectors through `Matrix.toEuclideanLin`, and carry the L² operator norm (Mathlib's scoped `Matrix.Norms.L2Operator` instances).
- The thesis's inner product ⟨x, y⟩ = Σ xⱼ ȳⱼ is linear in x, but Mathlib's ⟪x, y⟫ is linear in y, so ⟨x, y⟩ becomes ⟪y, x⟫.
- A matrix is Schur stable when its spectral radius over ℂ is less than 1 (`SchurStable`, through the embedding `toComplex 𝕜 : 𝕜 →+* ℂ`). `schurStable_iff` shows that this is σ(A) ⊆ D. Stage 1.2 proves it equivalent to ‖Aᵗ‖ ≤ c·aᵗ for some c > 0 and a < 1.
- Signals are sequences `ℕ → E`.
- Every declaration lives in the `LureStability` namespace, which is what the axiom audit covers.
- No module's name extends another's (`Foo/Basic.lean`, not `Foo.lean` next to `Foo/`), because the kernel re-check must run on one module at a time.
- Anything without a thesis number goes in Chapter 1 of the blueprint, so that every thesis item keeps its number there.
- Feedback matrices in a ball B_C(K, r) are complex, for real systems too (Finding F1). Admissible feedback and the loop shift are defined over the system's field, so for a real system the complex case applies them to the complexified system.
- For stabilisable and detectable systems, S_C(G) = {K ∈ A_C(D) : A_K is Schur stable}. This agrees with Definition 3.2.1 by Lemma 3.2.2.

## Named hypotheses

| Name | Thesis | Used by | Plan |
|---|---|---|---|
| `BoundedRealLemma` | Lemma 2.2.3, citing Wimmer [62, Thm 5.3] | Lemmas 2.2.4–2.2.6, 3.2.8, 3.2.9 and everything after them | Stated over ℂ in dissipation-inequality form; the real case is derived in Stage 4.4. Phase 6 proves it. |
| `PositiveRealLemma` | Lemma 2.2.8, citing [28] | Lemmas 2.2.9 and 3.2.13, which nothing later uses | Optional. Stated over ℂ (Finding F6). |
| `StableIffStabilisableDetectableHInf` | Lemma 3.2.2, citing [42, Thm 2] | Only the match between our S_C and Definition 3.2.1 | Its direction "stabilisable, detectable and G ∈ H∞ imply σ(A) ⊆ 𝔻" follows from `BoundedRealLemma` (Stage 4.15), and Stage 6.1 proves it without that lemma. A proof of the rest is a later block. |

Three further cited results are planned as theorems rather than hypotheses:

- Lemma 2.2.4 cites Haddad–Bernstein [22, Lemma 3.1]. Stages 4.12 and 4.13 derive it from Lemma 2.2.3 instead. For σ > max(1, ρ(A)), the system (A/σ, B/σ, C, D) is Schur stable and has transfer function G(σz), so Lemma 2.2.5 in its general form gives it a storage function. Controllability bounds these storage functions uniformly in σ. A limit as σ ↓ max(1, ρ(A)) then gives one for (A, B, C, D), because observability rules out ρ(A) > 1.
- Lemma 5.5.2 cites Hinrichsen–Pritchard [25, Thm 2.3.28] for "ℓ² gain = ‖G‖_H∞", and uses σ(A) ⊆ 𝔻 from Lemma 3.2.2. Stage 4.8 derives the lemma from `BoundedRealLemma` instead and needs neither. For every γ > ‖G‖_H∞, Lemma 2.2.5 in its general form gives a storage function, and summing its dissipation inequality bounds ‖π_t y‖₂² by γ²(‖π_t u‖₂² + V(x(0))). Splitting y into the free response and the response from x(0) = 0 gives the lemma with ‖G‖_H∞ itself.
- Proposition 3.2.15 cites [27, Prop 2.1] for the complex stability radius. Stage 5.4 proves it with the determinant identity from Stage 4.2.

## Part I stages

Each row is one pull request. Every stage produces the standard artefacts listed under [What counts as verified](#what-counts-as-verified); extra artefacts are noted in the row.

### Phase 0: Scaffolding

| Stage | Content | Status |
|---|---|---|
| 0.1 | Lean project pinned to a Mathlib release; CI workflow running `lake build`; a stub module. | done |
| 0.2 | CI gates: warnings fail the build; axiom audit; kernel re-check with `leanchecker`; every file imported. Extra artefact: deliberately bad commits (one with `sorry`, one with a home-made axiom) fail CI and are then reverted. | done |
| 0.3 | Blueprint skeleton: the 84 Part I items, Lemmas A.1.1–A.1.3, the definitions the thesis does not number, and their dependencies. Extra artefact: a dependency graph that Elvijs checks against the thesis. | done |
| 0.4 | Conventions module, with a statement card for the conventions above. | done |

### Phase 1: Linear systems, time domain only

| Stage | Content | Status |
|---|---|---|
| 1.1 | Definitions 2.1.1–2.1.2, 4.1.1 and 5.2.1: systems, behaviours and Lur'e behaviours; the solution formula x(t) = Aᵗ x(0) + Σ_{s<t} A^{t−1−s} B u(s). | done |
| 1.2 | Schur stability ⇔ ‖Aᵗ‖ ≤ c·aᵗ, via Gelfand's formula. | done |
| 1.3 | Lemma 3.2.3, assuming Schur stability of A directly. | done |
| 1.4 | Discrete Lyapunov equation: A Schur stable ⇒ there is Q > 0 with A\*QA − Q = −I. | done |
| 1.5 | Stabilisability and detectability; Lemma 2.3.1. | done |
| 1.6 | Lemma 2.2.1. | done |
| 1.7 | Definition 3.1.1; Lemma 3.1.2; the matrices (3.1.3); Lemma 3.1.4 (a) and (c); the first part of Lemma 3.1.5. Lemma 3.1.4 (c) is proved directly from the feedback definitions, without the Hautus test. | done |
| 1.8 | Definition 2.4.1 and Lemma 2.4.2. | done |

### Phase 2: Comparison functions and ISS

| Stage | Content | Status |
|---|---|---|
| 2.1 | Classes K, K∞ and KL; Lemmas 5.1.1–5.1.5. | done |
| 2.2 | Lemma 5.1.6. | done |
| 2.3 | Lemmas 5.1.7–5.1.9. | done |
| 2.4 | Definition 5.1.10; Lemmas 5.1.11–5.1.12. | done |
| 2.5 | Lemma 4.3.1; Lemmas 5.1.13–5.1.14. | done |
| 2.6 | Definitions 5.2.2–5.2.3; Proposition 5.2.4. | done |

### Phase 3: Main results from the certificate

| Stage | Content | Status |
|---|---|---|
| 3.1 | Definition 4.1.2; statements of Proposition 4.2.1 and Theorem 5.3.1 as `Prop`-valued definitions, with the certificate in place of the ball condition. | done |
| 3.2 | Proposition 4.2.1 (a). | done |
| 3.3 | Proposition 4.2.1 (b). | done |
| 3.4 | Proposition 4.2.1 (c). | done |
| 3.5 | Theorem 5.3.1, step 1: estimate (5.3.4) for V. | done |
| 3.6 | Theorem 5.3.1, step 2: construction of W and its estimate. | done |
| 3.7 | Theorem 5.3.1, step 3: V + W is an ISS-Lyapunov function. | done |
| 3.8 | Examples 4.2.3 and 5.3.3 as negative tests, with α in Example 5.3.3 corrected as in Finding F9. Extra artefact: proofs that each conclusion fails exactly when the dropped hypothesis fails. | done |

### Phase 4: Frequency-domain bridge

| Stage | Content | Status |
|---|---|---|
| 4.1 | Transfer functions; Definition 2.2.2, as the H∞ norm of the transfer function for Schur stable A; Definition 3.2.1 in state-space form; Lemma 3.1.3; Lemma 3.1.4 (b); the second part of Lemma 3.1.5. | done |
| 4.2 | Lemma 3.2.4; the identity det(zI − A_M) · det(I − DM) = det(zI − A) · det(I − G(z)M). | done |
| 4.3 | Lemma 3.2.5; Corollary 3.2.6; Lemma 3.2.7, via the identity from 4.2. | done |
| 4.4 | `BoundedRealLemma` over ℂ; the real case derived from it (Finding F3). | done |
| 4.5 | Lemmas 2.2.5 and 3.2.8, with the correction from Finding F14. | done |
| 4.6 | Proposition 4.2.1 and Theorem 5.3.1 as stated in the thesis. | done |
| 4.7 | Lemma 4.2.4, via the maximum modulus principle. | done |
| 4.8 | Definition 5.5.1; Lemma 5.5.2, from `BoundedRealLemma`. | done |
| 4.9 | Controllability and observability (Definition 2.1.1), and their invariance under loop shifting, output scaling and complexification. | done |
| 4.10 | Corollaries 4.2.2, 4.2.5 and 5.3.2, with the corrections from Findings F16 and F17. | done |
| 4.11 | Examples 4.2.6–4.2.8, with Example 4.2.8 corrected as in Finding F8. | done |
| 4.12 | Lemma 2.2.4, part 1: for σ > max(1, ρ(A)), storage functions for (A/σ, B/σ, C, D) from Lemma 2.2.5 in its general form, bounded uniformly in σ through controllability. | done |
| 4.13 | Lemma 2.2.4, part 2: the limit as σ ↓ max(1, ρ(A)), with observability ruling out ρ(A) > 1. | done |
| 4.14 | Lemmas 2.2.6 and 3.2.9, with the correction from Finding F15; Proposition 5.3.5, with the correction from Finding F2. | done |
| 4.15 | Proposition 5.5.3, by exponential weighting; Corollary 5.5.4. | done |

### Phase 5: Positive-real side

| Stage | Content | Status |
|---|---|---|
| 5.1 | Definition 2.2.7; Lemma 2.2.10; Lemma 3.2.10; Corollary 3.2.11; Proposition 3.2.12. | done |
| 5.2 | Proposition 4.2.9. | done |
| 5.3 | Proposition 5.4.1; Corollary 5.4.2, with the correction from Finding F20; Corollary 5.4.3, with the corrections from Finding F18. | done |
| 5.4 | Definition 3.2.14; Proposition 3.2.15; Corollaries 3.2.16–3.2.17, with the corrections from Finding F5. | done |
| 5.5 | Corollary 5.3.4, with the corrections from Finding F18. | done |
| 5.6 | Proposition 4.3.2, part 1: the system (A_{K₁}, B_{K₁}, LC_{K₁}, LD_{K₁}) of its proof and B_C(−LL♯, 1) ⊆ S_C(LG^{K₁}), with the correction from Finding F19. | done |
| 5.7 | Proposition 4.3.2 (circle criterion), with the correction from Finding F7. | done |
| 5.8 | Corollary 5.5.5, whose proof is that of Proposition 5.4.1 with Proposition 5.5.3; its key step (5.5.6) needs δ > 0 (Finding F21). | done |
| 5.9 | Lemmas 3.2.18–3.2.19; Lemma 3.2.19 for stabilizable and detectable systems. | done |

Optional, because nothing later in the thesis uses them: Lemmas 2.2.8, 2.2.9 and 3.2.13 (through `PositiveRealLemma`) and the rest of Appendix A.1.

### Phase 6: the bounded real lemma

This phase proves `BoundedRealLemma` and then removes it as a hypothesis. It needs only the dissipation inequality, not Wimmer's Riccati equation.

| Stage | Content | Status |
|---|---|---|
| 6.1 | Lemma 3.2.2, "stabilisable, detectable and G ∈ H∞ imply σ(A) ⊆ 𝔻", without the bounded real lemma. | done |
| 6.2 | The available storage: if for every ξ the energies Σ_{t<T} (‖y(t)‖² − ‖u(t)‖²) from x(0) = ξ are bounded above over all T and u, then their supremum V(ξ) is ⟨Pξ, ξ⟩ for some P ≥ 0, and V satisfies the dissipation inequality. | todo |
| 6.3 | The energy estimate, by the discrete Fourier transform. Let A be Schur stable, and let φ be a polynomial of degree d with ‖G(z)a + φ(z)C(zI − A)⁻¹b‖² ≤ ‖a‖² + ‖b‖² for all \|z\| = 1, a and b. Then the energies from x(0) = φ(A)b are at most ‖b‖². | todo |
| 6.4 | The polynomial φ. If ‖G‖_H∞ ≤ 1 and ‖G(z₀)‖ < 1 for some \|z₀\| = 1, then some φ satisfies the condition of Stage 6.3 and has all its zeros on \|z\| = 1, so φ(A) is invertible. | todo |
| 6.5 | `BoundedRealLemma` as a theorem. | todo |
| 6.6 | Remove the hypothesis `BoundedRealLemma` from every statement. | todo |

The argument, with the points to check:

- **Stage 6.2.** The energy q_T(ξ, u) is a quadratic form in (ξ, u) jointly. So q_T(ξ + ξ', u + u') + q_T(ξ − ξ', u − u') = 2q_T(ξ, u) + 2q_T(ξ', u'), and the supremum over u satisfies the parallelogram law. V ≥ 0 because u = 0 is allowed. Starting with one step (ξ, u) gives V(Aξ + Bu) + ‖y‖² − ‖u‖² ≤ V(ξ).
- **Stage 6.3.** Write φ(z) = Σ φ_k z^k. Drive the state with v(t) := φ_{d−t}b for t ≤ d and the input with 0, so that x(d + 1) = φ(A)b, and then apply u. Take the N-periodic response to this pair for large N. At each N-th root of unity ω the transform of the output is G(ω)û(ω) + ω^{-d}φ(ω)C(ωI − A)⁻¹b, up to the convention for shifts. The assumption and Parseval for ℤ/N give Σ‖y‖² ≤ Σ‖u‖² + ‖b‖². As N → ∞ the periodic response tends to the response from rest, because A^N → 0.
- **Stage 6.4.** On \|z\| = 1, I − GG* ≥ δI with δ := det(I − GG*), because the eigenvalues of I − GG* are in [0, 1]. The product \|det(zI − A)\|^{2p} δ is \|Q\| for a polynomial Q, and Q ≠ 0 because δ(z₀) > 0. Let φ be a small multiple of the product of the factors of Q with zeros on \|z\| = 1. The other factors are bounded below there, so \|φ\|²‖C(zI − A)⁻¹‖² ≤ δ, which is what Stage 6.3 needs. This is where ‖G(z₀)‖ < 1 enters. It is the step that deals with uncontrollable states.

## Later blocks

- **Cited results.** The rest of Lemma 3.2.2, and optionally Lemma 2.2.8.
- **Part II** (Chapters 7–10, Appendices C–D, Proposition 5.1.15 with Finding F10). Carathéodory and maximal solutions (Appendix D); the chain rule for absolutely continuous functions (Lemma 7.2.4); the continuous-time Lyapunov equation and bounded real lemma (proved in Appendix C); Proposition 8.2.1; Theorem 9.2.1; Corollaries 9.3.2–9.3.3.
- **Part III** (Chapters 11–13). Polynomial matrices (row reduced, unimodular, coprime); the Z-transform; realisation theory (Theorems 11.3.3, 11.4.5 and 11.4.8); then Propositions 12.1.7 and 12.1.10 and Theorem 12.1.13.

## Findings in the thesis

**F1. Real systems and complex feedback balls.** Definitions 3.1.1 and 3.2.1 take K ∈ F^{m×p}, but B_C(K, r) is a ball in ℂ^{m×p}. For F = ℝ the ball condition B_C(K, r) ⊆ S_C(G) can never hold as written, because the ball contains non-real matrices. The proofs of Lemmas 3.2.5 and 3.2.7 already work in ℂ^{m×p}, and Part II's Definition 7.6.1 uses ℂ^{m×p}. Resolution: define A_C and S_C over ℂ for both fields.

**F2. Hypotheses of Proposition 5.3.5.** The proposition assumes a stabilisable and detectable system. The sentence introducing it and its proof, which uses Lemma 3.2.9, need a controllable and observable one. Resolution: state it for controllable and observable systems, which is how Theorem 12.1.13 uses it. Whether the stated version holds is open.

**F3. Bounded real lemma over ℝ.** Lemma 2.2.3 extends Wimmer's complex result to ℝ "by inspection". In dissipation-inequality form the real case follows from the complex one. Apply the complex result to the complexified system and take Re P: for real ξ, ⟨Pξ, ξ⟩ = ⟨(Re P)ξ, ξ⟩. Real L and W then come from factoring the negative semi-definite real matrix of the bounded real equations. Resolution: Stage 4.4 proves this.

**F4. Typo in the proof of Theorem 5.3.1.** In (5.3.8) the left-hand side should read α₁(a s₁ + s₂), not α(a s₁ + s₂).

**F5. Stability radius results.** Definition 3.2.14 defines r_C(A; B, C) only when σ(A) ⊆ D, but Proposition 3.2.15 and Corollaries 3.2.16–3.2.17 do not assume it. For Proposition 3.2.15 and Corollary 3.2.17 the assumption is clearly intended. Corollary 3.2.16 (c) concerns A_K, and (a) or (b) makes A_K stable only for stabilisable and detectable systems: for A = 2, B = 0 and C = 0, (a) and (b) hold for every K and r, but σ(A_K) = {2}. Corollary 3.2.17 also leaves the centre K of the ball B_C(K, r) unbound; with K = 0 it follows from Proposition 3.2.15 and Lemma 3.2.7. Resolution: Lean defines r_C for every A, as 0 when A is not Schur stable. Proposition 3.2.15 assumes σ(A) ⊆ D. Corollary 3.2.16 assumes (A, B, C, 0) stabilisable and detectable. Corollary 3.2.17 centres the ball at 0, and with Lean's r_C needs no assumption on σ(A).

**F6. Positive real lemma over ℂ.** Lemma 2.2.8 is stated for real systems, as in its source [28]. The proof of Lemma 2.2.9 also uses it for F = ℂ. The proof of Lemma 3.2.13 applies it to (A_N, B_N, 2λC_N, I + 2λD_N), which is complex because λ ∈ ℂ, although Lemma 3.2.13 assumes a real system. Resolution: state `PositiveRealLemma` over ℂ. This assumes more than the cited source. The real case of Lemma 2.2.9 then follows as in Finding F3.

**F7. Continuity in Proposition 4.3.2 (b).** Part (b) does not assume f continuous. Its proof applies Proposition 4.2.9 (b), which does, and the statement fails without it. Take the controllable and observable system (½, 1, 1, 0) ∈ Σ(1, 1, 1; ℝ), whose transfer function is g(z) = 1/(z − ½), and K₁ = ½, K₂ = −½. Then (1 − K₂g)/(1 − K₁g) = z/(z − 1) is positive real, and K = 0, so L D^K = 0. Let f(ξ) := ½(2 − |ξ|)ξ for 1 < |ξ| ≤ 2 and f(ξ) := 0 otherwise. Then |f(ξ)| < ½|ξ| for ξ ≠ 0, which is (4.3.2). From x(0) = 3/2 the state is x(t) = 1 + ε_t with ε₀ = ½ and ε_{t+1} = ε_t(1 − ε_t)/2 > 0, so x(t) → 1 and the system is not globally asymptotically stable. Resolution: add "f is continuous" to (b), as in Propositions 4.2.1 (b) and 4.2.9 (b). A weaker semicontinuity condition would also do, but Elvijs chose continuity, which matches the thesis's other (b) parts.

**F8. Example 4.2.8.** The example applies Proposition 4.2.1 (b), which needs f continuous, but f₃ jumps at ±1: f₃(ξ) → ∓½ as ξ → ±1 from inside, while f₃(±1) = 0. Finding F7 shows that (b) can fail without continuity. The example's conclusion still holds by direct computation. Resolution: cut off at ½ instead of 1, that is f₃(ξ) := ξ(½ − |ξ|) for |ξ| < ½ and f₃(ξ) := 0 otherwise. This f₃ is continuous, still satisfies |f₃(ξ)| < ½|ξ| for ξ ≠ 0, and the thesis's argument against exponential stability goes through as before.

**F9. Example 5.3.3.** The function α(s) := ½ − e^{−s} has α(0) = −½, so it is not in K. With α(s) := ½(1 − e^{−s}) the example works as written: α ∈ K \ K∞ and α(s) ≤ ½s, so f satisfies (5.3.2) with this α; no α₁ ∈ K∞ fits; and d ≡ 1 + ε gives x(t + 1) ≥ x(t) + ε. Resolution: use α(s) := ½(1 − e^{−s}).

**F10. Proof of Proposition 5.1.15.** With f(s) := s ∧ f̃(s), s² f(s²) = s⁴ ∧ sα(s), not s³ ∧ sα(s), so η should be s ↦ s⁴ ∧ sα(s). In the closing chain of inequalities the first, ∫f ≥ ∫f̃, is reversed, since f ≤ f̃, and the last needs the lower limit (α⁻¹(1))² instead of α⁻¹(1). The conclusion stands: f = f̃ on [c₁, ∞), and f̃(s) ≥ s^{−1/2} for s ≥ (α⁻¹(1))². The statement is unaffected.

**F11. Typo in the proof of Lemma 2.3.1.** The proof takes H ∈ F^{n×m}; for A + HC to be defined, H ∈ F^{n×p}.

**F12. Proof of Proposition 4.2.1 (c).** Global exponential stability bounds ‖y(t)‖ as well as ‖x(t)‖, but the proof bounds only ‖x(t)‖. The missing bound follows from the proof's own estimate V(x(t + 1)) − V(x(t)) ≤ −δ²‖y(t)‖². That estimate needs δ ≤ r, which the thesis uses silently; replacing δ by min(δ, r) keeps (4.2.3). Two displays also drop squares: (4.2.4) should end in −r²‖y(t)‖², and the first display of the proof of (c) should read (r − δ)²‖y(t)‖² − r²‖y(t)‖². Resolution: Stage 3.4 proves (c) as stated, with the bound on ‖y(t)‖ included.

**F13. Example 4.2.3 and Proposition 4.2.1 (b).** The example's f(ξ) := diag(0, ½)ξ has ‖f(ξ)‖ = ½‖ξ‖ at ξ = (0, 1), so it does not satisfy the strict inequality (4.2.2) of Proposition 4.2.1 (b). The example therefore shows only that (a) needs ‖D^K‖ < 1/r, although the thesis claims it for (b) as well. The claim holds: the continuous f(ξ) := (0, ½ min(1, |ξ₁|) ξ₂) satisfies (4.2.2), and from x(0) = (1, 0) the output equation leaves y(0)₂ free, so the system is not globally stable. Resolution: Stage 3.8 uses this f for (b).

**F14. Proof of Lemma 3.2.8.** The proof applies Lemma 2.2.5 to the loop-shifted system, which needs ‖G^K(z₀)‖ < ‖G^K‖_H∞. The hypotheses give only ‖G^K(z₀)‖ < 1/r and ‖G^K‖_H∞ ≤ 1/r. When ‖G^K‖_H∞ < 1/r and G^K is constant, Lemma 2.2.5 does not apply. An example is (A, B, C, D) = (0, 0, 0, d) with d ≠ 0, K = 0 and 0 < r < 1/|d|. The statement still holds. The proof of Lemma 2.2.5 needs only ‖G‖_H∞ ≤ 1/ρ and ‖G(z₀)‖ < 1/ρ for some |z₀| = 1, not ρ = ‖G‖_H∞⁻¹, and ρ := r gives Lemma 3.2.8. Resolution: Stage 4.5 proves Lemma 2.2.5 in this form.

**F15. Hypotheses of Lemma 2.2.6.** The lemma assumes a controllable and detectable system. Its proof is "an almost identical line of reasoning" to that of Lemma 2.2.5, with Lemma 2.2.4 in place of Lemma 2.2.3, and Lemma 2.2.4 needs a controllable and observable system. The statement still holds: the quotient by the unobservable subspace is controllable and observable and has the same transfer function, and P pulls back from it. Its only use, in the proof of Lemma 3.2.9, has an observable system. Resolution: Stage 4.14 states Lemma 2.2.6 for controllable and observable systems.

**F16. Corollary 4.2.2 (a) and (b).** The corollary is Proposition 4.2.1 with K = 0, and parts (a) and (b) assume ‖D‖ sup ‖f(ξ)‖/‖ξ‖ < 1 where Proposition 4.2.1 needs ‖D‖ < 1/r. The radius r is left implicit. With r := ‖G‖_H∞⁻¹, the hypothesis ‖G‖_H∞‖f(ξ)‖ ≤ ‖ξ‖ is the sector condition, but ‖D‖ < ‖G‖_H∞ can fail: ‖D‖ ≤ ‖G‖_H∞ always, with equality possible. The statements still hold. When ‖D‖ = ‖G‖_H∞, the assumption forces sup ‖f(ξ)‖/‖ξ‖ < ‖G‖_H∞⁻¹, and part (c) gives global exponential stability. Resolution: Stage 4.10 proves (a) and (b) by this case split.

**F17. Corollary 4.2.5 assumes more than it needs.** The corollary assumes that the transfer function g is not constant, so that Lemma 4.2.4 gives |d^k| < 1/r. But Lemma 4.2.4 needs only that |g^k| is not the constant 1/r on |z| > 1, and the corollary's hypothesis |g^k(z₀)| < ‖g^k‖_H∞ already rules that out: if |g^k| ≡ 1/r there, then |g^k(z₀)| = 1/r ≥ ‖g^k‖_H∞ by continuity at z₀. The argument needs neither the non-constancy nor a SISO system. Resolution: Stage 4.10 states the corollary for any number of inputs and outputs, without the non-constancy assumption.

**F18. Sector condition of Corollary 5.3.4.** As printed, (5.3.10) reads k₁ξ² + ξα(|ξ|) ≤ f(ξ)ξ ≤ k₂ξ² − ξα(|ξ|). For ξ < 0 the terms ±ξα(|ξ|) widen the sector instead of narrowing it, so the proof's step to |f(ξ) − kξ| ≤ r|ξ| − α(|ξ|) fails, and so does the corollary. Take the Schur stable system (½, ½, 1, 0) ∈ Σ(1, 1, 1; ℝ), whose transfer function is g(z) = 1/(2z − 1), with k₁ = −1 and k₂ = 1. Then (1 − g)/(1 + g) = (z − 1)/z is positive real, and for k = 0, |g(−1)| = ⅓ < 1 = ‖g‖_H∞. With α(s) := s/2, the function f(ξ) := 3ξ/2 for ξ < 0 and f(ξ) := 0 for ξ ≥ 0 satisfies (5.3.10) as printed, but from x(0) = −1 the state is x(t) = −(5/4)^t. The step holds with |ξ|α(|ξ|) in place of ξα(|ξ|). Moreover, at ξ = 0 the condition says nothing about f(0), while (5.3.2) in Theorem 5.3.1 forces f(0) = 0. For the same system, f(0) := 1 and f(ξ) := 0 for ξ ≠ 0 satisfy the corrected condition, but from x(0) = 0 the state is x(1) = ½. Corollary 5.4.3 has the same sector condition, and its proof takes the same step "as in the proof of Corollary 5.3.4". The system above is controllable and observable, so both counterexamples apply to it too. Resolution: Stages 5.5 and 5.3 state Corollaries 5.3.4 and 5.4.3 with |ξ|α(|ξ|) and assume f(0) = 0.

**F19. Proof of Proposition 4.3.2.** The proof checks, with the Hautus tests, that (A_{K₁}, B_{K₁}, LC_{K₁}, LD_{K₁}) is stabilizable and detectable, and then applies Proposition 4.2.9, which needs a controllable and observable system. The system is controllable and observable: loop shifting preserves both properties, and observability of (A_{K₁}, C_{K₁}) passes to (A_{K₁}, LC_{K₁}) because L is injective. Resolution: Stage 5.6 proves this.

**F20. Typo in Corollary 5.4.2.** The corollary introduces K ∈ F^{m×p}, but its hypotheses, "I − K₂G is positive real" and Re⟨f(ξ), f(ξ) − K₂ξ⟩ ≤ −‖ξ‖α(‖ξ‖), use K₂. It is Proposition 5.4.1 with K₁ = 0 and K₂ = K. Resolution: Stage 5.3 states it with K.

**F21. Step (5.5.6) needs δ > 0.** The sketch of the proof of Corollary 5.5.5 claims that, "for any δ ≥ 0", some δ₁ ∈ (0, 1) gives ‖LL♯ξ‖² − δ‖L♯ξ‖² ≤ (1 − δ₁)‖ξ‖² for all ξ. For δ = 0 this fails whenever p ≥ 1: at ξ = Lζ with ζ ≠ 0, LL♯ξ = ξ ≠ 0. The sketch's own choice δ₁ := δc is positive only for δ > 0. Corollary 5.5.5 assumes δ > 0, so it is unaffected. Resolution: Stage 5.8 takes the step from Lemma 4.3.1 (c), which assumes δ > 0.

## Workflow

- One branch per stage, named `stage/<id>-<slug>`. Commits follow Conventional Commits.
- Pull request titles read `Stage <id>: <summary>`. The description lists the thesis references, the verification checklist and any statement cards.
- Every pull request targets `main`. Its description names the pull request it depends on, and links to a comparison that shows only its own changes. The next one to review is the one that depends on nothing open.
- Elvijs reviews and merges, with merge commits, so that the later branches keep a shared history with `main`. Each stage's pull request also updates that stage's status in this file.
