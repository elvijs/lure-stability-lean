module

public import LureStability.ScaledStorage
public import Mathlib.Topology.MetricSpace.Sequences

/-!
# Lemma 2.2.4: the bounded real lemma for controllable and observable systems

The thesis cites Lemma 2.2.4 (p. 22) from Haddad and Bernstein [22, Lemma 3.1]. Here it is a
theorem, derived from Lemma 2.2.3 (`BoundedRealLemma`): a controllable and observable system with
`‖G‖_H∞ ≤ 1` has a positive semi-definite `P` with `V(Aξ + Bu) − V(ξ) ≤ ‖u‖² − ‖Cξ + Du‖²` for all
`ξ` and `u` (`BoundedRealLemma.exists_posSemidef_isDissipative_of_minimal`). As for Lemma 2.2.3,
Lean states the conclusion in dissipation-inequality form.

The proof completes the argument begun in `LureStability.ScaledStorage`. Let `σ₀ ≥ 1` bound the
moduli of the eigenvalues of `A`, with `σ₀ = 1` or `σ₀ = |μ|` for some eigenvalue `μ`
(`exists_spectrum_bound`). For `σₖ := σ₀ + 1/(k + 1)`, `BoundedRealLemma.exists_storage_scaled`
gives a positive semi-definite `Pₖ` with `V(Aξ + Bu) − σₖ²V(ξ) ≤ σₖ²‖u‖² − ‖Cξ + Du‖²`, and
controllability bounds `‖Pₖ‖ ≤ (σ₀ + 1)^{2n}K`. By the Bolzano–Weierstrass theorem a subsequence
converges to some `P`. It is positive semi-definite, and the inequality passes to the limit with
`σ₀` in place of `σₖ`. If `σ₀ = |μ|` for an eigenvalue `μ` with eigenvector `v`, the inequality at
`ξ = v` and `u = 0` gives `0 ≤ −‖Cv‖²`. Then `CAᵏv = μᵏCv = 0` for every `k`, against
observability. So `σ₀ = 1`, and the limit inequality is the dissipation inequality.

The case `𝕜 = ℝ` follows from the complexified system, as for Lemma 2.2.3 (Finding F3).
-/

@[expose] public section

open Filter Matrix RCLike Topology
open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

namespace LureStability

variable {𝕜 : Type*} [RCLike 𝕜] {m n p : ℕ}

/-- At a fixed `x`, the quadratic form `⟨Px, x⟩` is continuous in `P`. -/
theorem continuous_re_inner_toEuclideanLin (x : EuclideanSpace ℂ (Fin n)) :
    Continuous fun P : Matrix (Fin n) (Fin n) ℂ ↦ re ⟪x, toEuclideanLin P x⟫_ℂ := by
  simp only [inner_toEuclideanLin_eq_sum]
  exact RCLike.continuous_re.comp (continuous_finsetSum _ fun i _ ↦
    (continuous_finsetSum _ fun j _ ↦ (continuous_id.matrix_elem i j).mul continuous_const).mul
      continuous_const)

/-- `σ₀ := max(1, ρ(A))`: a bound `σ₀ ≥ 1` on the moduli of the eigenvalues of `A` that is `1` or
the modulus of one of them. -/
theorem exists_spectrum_bound (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ σ₀ : ℝ, 1 ≤ σ₀ ∧ (∀ μ ∈ spectrum ℂ A, ‖μ‖ ≤ σ₀) ∧
      (σ₀ = 1 ∨ ∃ μ ∈ spectrum ℂ A, ‖μ‖ = σ₀) := by
  by_cases h : ∃ μ ∈ spectrum ℂ A, 1 < ‖μ‖
  · obtain ⟨μ₀, hμ₀, hμ₀1⟩ := h
    obtain ⟨μ, hμ, hmax⟩ :=
      Set.exists_max_image _ (fun z : ℂ ↦ ‖z‖) (Matrix.finite_spectrum _) ⟨μ₀, hμ₀⟩
    exact ⟨‖μ‖, (hμ₀1.trans_le (hmax μ₀ hμ₀)).le, hmax, Or.inr ⟨μ, hμ, rfl⟩⟩
  · exact ⟨1, le_rfl, fun μ hμ ↦ not_lt.mp fun h1 ↦ h ⟨μ, hμ, h1⟩, Or.inl rfl⟩

/-- Lemma 2.2.4 over `ℂ`: a controllable and observable complex system with `‖G‖_H∞ ≤ 1` has a
positive semi-definite `P` with `V(Aξ + Bu) − V(ξ) ≤ ‖u‖² − ‖Cξ + Du‖²` for all `ξ` and `u`. -/
theorem BoundedRealLemma.exists_posSemidef_isDissipative_of_minimal_complex
    (hBRL : BoundedRealLemma) (S : LinearSystem ℂ m n p) (hC : S.Controllable)
    (hO : S.Observable) (hG : hInfNorm S.transferFunction ≤ 1) :
    ∃ P : Matrix (Fin n) (Fin n) ℂ, P.PosSemidef ∧ S.IsDissipative P := by
  obtain ⟨σ₀, hσ₀1, hσ₀A, hσ₀⟩ := exists_spectrum_bound S.A
  have hk : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1) := fun k ↦ Nat.one_div_pos_of_nat
  have hk1 : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ≤ 1 := fun k ↦
    (div_le_one₀ (by positivity)).mpr (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  -- Storage functions for `σₖ := σ₀ + 1/(k + 1)`, all bounded by `(σ₀ + 1)^{2n}K`.
  have hseq : ∀ k : ℕ, ∃ P : Matrix (Fin n) (Fin n) ℂ, P.PosSemidef ∧
      ∀ ξ u, re ⟪toEuclideanLin S.A ξ + toEuclideanLin S.B u,
          toEuclideanLin P (toEuclideanLin S.A ξ + toEuclideanLin S.B u)⟫_ℂ -
        (σ₀ + 1 / ((k : ℝ) + 1)) ^ 2 * re ⟪ξ, toEuclideanLin P ξ⟫_ℂ ≤
          (σ₀ + 1 / ((k : ℝ) + 1)) ^ 2 * ‖u‖ ^ 2 -
            ‖toEuclideanLin S.C ξ + toEuclideanLin S.D u‖ ^ 2 := fun k ↦
    hBRL.exists_storage_scaled S hG (by linarith [hk k])
      fun μ hμ ↦ (hσ₀A μ hμ).trans_lt (by linarith [hk k])
  choose P hP hdiss using hseq
  obtain ⟨K, hK, hKb⟩ := hC.exists_norm_le
  have hbound : ∀ k, ‖P k‖ ≤ (σ₀ + 1) ^ (2 * n) * K := fun k ↦ by
    refine (hKb (σ₀ + 1 / ((k : ℝ) + 1)) (by linarith [hk k]) (P k) (hP k)
      fun ξ u ↦ ?_).trans ?_
    · linarith [hdiss k ξ u, sq_nonneg ‖toEuclideanLin S.C ξ + toEuclideanLin S.D u‖]
    · exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by linarith [hk k]) (by linarith [hk1 k]) _) hK
  -- By the Bolzano–Weierstrass theorem, a subsequence converges.
  have : ProperSpace (Matrix (Fin n) (Fin n) ℂ) := FiniteDimensional.proper_rclike ℂ _
  obtain ⟨P₀, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded
    (Metric.isBounded_closedBall (x := (0 : Matrix (Fin n) (Fin n) ℂ))
      (r := (σ₀ + 1) ^ (2 * n) * K)) fun k ↦ mem_closedBall_zero_iff.mpr (hbound k)
  have hP₀ : P₀.PosSemidef :=
    isClosed_setOfPred_posSemidef.mem_of_tendsto hlim (Eventually.of_forall fun k ↦ hP (φ k))
  have hσlim : Tendsto (fun k ↦ σ₀ + 1 / (((φ k : ℕ) : ℝ) + 1)) atTop (𝓝 σ₀) := by
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ σ₀) atTop (𝓝 σ₀)).add
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h
    exact h.comp hφ.tendsto_atTop
  -- The limit satisfies the inequality with `σ₀` in place of `σₖ`.
  have hlimit : ∀ ξ u, re ⟪toEuclideanLin S.A ξ + toEuclideanLin S.B u,
        toEuclideanLin P₀ (toEuclideanLin S.A ξ + toEuclideanLin S.B u)⟫_ℂ -
      σ₀ ^ 2 * re ⟪ξ, toEuclideanLin P₀ ξ⟫_ℂ ≤
        σ₀ ^ 2 * ‖u‖ ^ 2 - ‖toEuclideanLin S.C ξ + toEuclideanLin S.D u‖ ^ 2 := by
    intro ξ u
    have hV : ∀ x, Tendsto (fun k ↦ re ⟪x, toEuclideanLin (P (φ k)) x⟫_ℂ) atTop
        (𝓝 (re ⟪x, toEuclideanLin P₀ x⟫_ℂ)) := fun x ↦
      ((continuous_re_inner_toEuclideanLin x).tendsto P₀).comp hlim
    exact le_of_tendsto_of_tendsto' ((hV _).sub ((hσlim.pow 2).mul (hV ξ)))
      (((hσlim.pow 2).mul tendsto_const_nhds).sub tendsto_const_nhds) fun k ↦ hdiss (φ k) ξ u
  -- No eigenvalue of `A` has modulus `σ₀`: an eigenvector `v` would have `Cv = 0`.
  have hσ₀eq : σ₀ = 1 := by
    obtain h1 | ⟨μ, hμ, hμσ⟩ := hσ₀
    · exact h1
    exfalso
    obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.mpr (mem_spectrum_iff_det.mp hμ)
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hv
    have hAv : toEuclideanLin S.A (WithLp.toLp 2 v) = μ • WithLp.toLp 2 v := by
      rw [toLpLin_apply, WithLp.ofLp_toLp, ← hv, WithLp.toLp_smul]
    have hVμ : re ⟪μ • WithLp.toLp 2 v, toEuclideanLin P₀ (μ • WithLp.toLp 2 v)⟫_ℂ =
        ‖μ‖ ^ 2 * re ⟪WithLp.toLp 2 v, toEuclideanLin P₀ (WithLp.toLp 2 v)⟫_ℂ := by
      rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc,
        ← Complex.normSq_eq_conj_mul_self, RCLike.re_to_complex, RCLike.re_to_complex,
        Complex.re_ofReal_mul, Complex.normSq_eq_norm_sq]
    have h := hlimit (WithLp.toLp 2 v) 0
    rw [map_zero, add_zero, map_zero, add_zero, hAv, hVμ, norm_zero, hμσ] at h
    have hsq : ‖toEuclideanLin S.C (WithLp.toLp 2 v)‖ ^ 2 ≤ 0 := by linarith
    have hCv : S.C *ᵥ v = 0 := by
      have h0 := norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp (le_antisymm hsq (sq_nonneg _)))
      rw [toLpLin_apply, WithLp.ofLp_toLp] at h0
      exact congrArg WithLp.ofLp h0
    have hpow : ∀ k : ℕ, S.A ^ k *ᵥ v = μ ^ k • v := by
      intro k
      induction k with
      | zero => rw [pow_zero, pow_zero, one_mulVec, one_smul]
      | succ k ih =>
        rw [pow_succ' S.A k, ← mulVec_mulVec, ih, mulVec_smul, ← hv, smul_smul, pow_succ μ k]
    refine hv0 (LinearSystem.observable_iff.mp hO v fun k ↦ ?_)
    rw [← mulVec_mulVec, hpow, mulVec_smul, hCv, smul_zero]
  refine ⟨P₀, hP₀, ?_⟩
  intro ξ u
  have h := hlimit ξ u
  rw [hσ₀eq, one_pow, one_mul, one_mul] at h
  exact h

/-- Lemma 2.2.4: a controllable and observable system with `‖G‖_H∞ ≤ 1` has a positive
semi-definite `P` with `V(Aξ + Bu) − V(ξ) ≤ ‖u‖² − ‖Cξ + Du‖²` for all `ξ` and `u`. The thesis
cites it from Haddad and Bernstein [22, Lemma 3.1]; here it follows from Lemma 2.2.3. -/
theorem BoundedRealLemma.exists_posSemidef_isDissipative_of_minimal (hBRL : BoundedRealLemma)
    (S : LinearSystem 𝕜 m n p) (hC : S.Controllable) (hO : S.Observable)
    (hG : hInfNorm S.complexify.transferFunction ≤ 1) :
    ∃ P : Matrix (Fin n) (Fin n) 𝕜, P.PosSemidef ∧ S.IsDissipative P := by
  obtain ⟨P, hP, hdiss⟩ := hBRL.exists_posSemidef_isDissipative_of_minimal_complex S.complexify
    hC.complexify hO.complexify hG
  exact ⟨P.map (fromComplex 𝕜), posSemidef_map_fromComplex hP, hdiss.map_fromComplex⟩

end LureStability
