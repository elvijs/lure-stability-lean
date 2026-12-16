module

public import LureStability.Certificate
public import LureStability.OmegaLimit
public import LureStability.QuadraticForm
public import LureStability.StateBound

/-!
# Proposition 4.2.1 from the certificate

* Proposition 4.2.1 (a) (pp. 43–44): `proposition421a`.
* Proposition 4.2.1 (b) (pp. 44–45): `proposition421b`.

The proof of (a) follows the thesis:

1. Along a trajectory, `V(x(t))` does not increase.
2. With `ker P ⊆ ker C` this bounds `‖Cx(t)‖` by `‖x(0)‖` (`exists_norm_sq_le_of_ker_le`).
3. The output equation of the loop-shifted system and `‖D^K‖ < 1/r` then bound `‖y(t)‖`.
4. The state bound for the Schur stable `A_K` (Lemma 3.2.3) bounds `‖x(t)‖`.

So does the proof of (b). Continuity and `p ≥ 1` give `f(0) = 0`, so (a) applies. Every point
`ξ` of the ω-limit set of `y` (Lemma 2.4.2) has `‖f(ξ) − Kξ‖ ≥ r‖ξ‖`, because `V(x(t))`
converges; so `ξ = 0`, and `y(t) → 0`. Then `x(t) → 0`, because a Schur stable system with
input tending to `0` has state tending to `0` (`LinearSystem.tendsto_state_of_schurStable`).
-/

@[expose] public section

open Filter Matrix RCLike Topology
open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

namespace LureStability

variable {𝕜 : Type*} [RCLike 𝕜] {m n p : ℕ}

/-- `⟨Pξ, ξ⟩ ≤ ‖P‖ ‖ξ‖²`. -/
theorem re_inner_le_norm_mul_sq (P : Matrix (Fin n) (Fin n) 𝕜) (ξ : EuclideanSpace 𝕜 (Fin n)) :
    re ⟪ξ, toEuclideanLin P ξ⟫_𝕜 ≤ ‖P‖ * ‖ξ‖ ^ 2 :=
  calc re ⟪ξ, toEuclideanLin P ξ⟫_𝕜 ≤ ‖⟪ξ, toEuclideanLin P ξ⟫_𝕜‖ := re_le_norm _
    _ ≤ ‖ξ‖ * ‖toEuclideanLin P ξ‖ := norm_inner_le_norm _ _
    _ ≤ ‖ξ‖ * (‖P‖ * ‖ξ‖) :=
        mul_le_mul_of_nonneg_left (norm_toEuclideanLin_apply_le P ξ) (norm_nonneg ξ)
    _ = ‖P‖ * ‖ξ‖ ^ 2 := by ring

/-- For positive semi-definite `P` with `ker P ⊆ ker C`, some `M ≥ 0` has `‖Cξ‖² ≤ M⟨Pξ, ξ⟩`.
This is the step `CΠ = C` in the proof of Proposition 4.2.1 (a). -/
theorem exists_norm_sq_le_of_ker_le {P : Matrix (Fin n) (Fin n) 𝕜} (hP : P.PosSemidef)
    (C : Matrix (Fin p) (Fin n) 𝕜)
    (hker : LinearMap.ker (toEuclideanLin P) ≤ LinearMap.ker (toEuclideanLin C)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ, ‖toEuclideanLin C ξ‖ ^ 2 ≤ M * re ⟪ξ, toEuclideanLin P ξ⟫_𝕜 := by
  obtain ⟨Pr, hidem, hkerPr, c, hc, hcV⟩ := exists_projection_of_posSemidef hP
  refine ⟨‖C‖ ^ 2 / c, by positivity, fun ξ ↦ ?_⟩
  -- `ξ − Πξ ∈ ker Π ⊆ ker C`, so `Cξ = CΠξ`.
  have hξ : toEuclideanLin C ξ = toEuclideanLin C (Pr ξ) := by
    have h : ξ - Pr ξ ∈ LinearMap.ker Pr := by
      rw [LinearMap.mem_ker, map_sub, ← mul_apply_eq_comp, hidem.eq, sub_self]
    rw [hkerPr] at h
    have h' := hker h
    rwa [LinearMap.mem_ker, map_sub, sub_eq_zero] at h'
  rw [hξ, div_mul_eq_mul_div, le_div_iff₀ hc]
  calc ‖toEuclideanLin C (Pr ξ)‖ ^ 2 * c ≤ (‖C‖ * ‖Pr ξ‖) ^ 2 * c := by
        gcongr
        exact norm_toEuclideanLin_apply_le C _
    _ = ‖C‖ ^ 2 * (c * ‖Pr ξ‖ ^ 2) := by ring
    _ ≤ ‖C‖ ^ 2 * re ⟪ξ, toEuclideanLin P ξ⟫_𝕜 := by
        gcongr
        exact hcV ξ

/-- Proposition 4.2.1 (a) from the certificate (pp. 43–44): if `‖D^K‖ < 1/r` and
`‖f(ξ) − Kξ‖ ≤ r‖ξ‖` for all `ξ`, then `(A, B, C, D, f)` is globally stable. -/
theorem proposition421a : Proposition421a 𝕜 := by
  intro m n p S K r f hr hcert hD hf
  obtain ⟨P, hP, hker, hV⟩ := hcert.exists_storage
  obtain ⟨M, hM0, hM⟩ := exists_norm_sq_le_of_ker_le hP S.C hker
  obtain ⟨c, hc, a, ha, hstate⟩ :=
    (S.loopShift K).norm_state_le_of_schurStable hcert.schurStable
  have hrD : r * ‖(S.loopShift K).D‖ < 1 := by
    rw [lt_div_iff₀ hr] at hD
    linarith
  -- `‖Cx(t)‖ ≤ c₃‖x(0)‖` and `‖y(t)‖ ≤ c₄‖x(0)‖`.
  obtain ⟨c₃, hc₃⟩ : ∃ c₃ : ℝ, c₃ = Real.sqrt (M * ‖P‖) := ⟨_, rfl⟩
  obtain ⟨c₄, hc₄⟩ : ∃ c₄ : ℝ,
      c₄ = ‖(1 - S.D * K)⁻¹‖ * c₃ / (1 - r * ‖(S.loopShift K).D‖) := ⟨_, rfl⟩
  have hc₃0 : 0 ≤ c₃ := hc₃ ▸ Real.sqrt_nonneg _
  have hc₄0 : 0 ≤ c₄ := by
    rw [hc₄]
    exact div_nonneg (by positivity) (by linarith)
  refine ⟨c * (1 + r * c₄) + c₄ + 1, by positivity, fun x y hxy ↦ ?_⟩
  have hbeh : (f ∘ y, x, y) ∈ S.behaviour := hxy
  have hbehK := (S.mem_behaviour_loopShift_iff hcert.admissible _ x y).1 hbeh
  -- `V(x(t))` does not increase, because `‖f(y) − Ky‖ ≤ r‖y‖`.
  have hVmono (t : ℕ) :
      re ⟪x t, toEuclideanLin P (x t)⟫_𝕜 ≤ re ⟪x 0, toEuclideanLin P (x 0)⟫_𝕜 := by
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
      have h1 := hV _ x y hbeh t
      have h2 : ‖f (y t) - toEuclideanLin K (y t)‖ ^ 2 ≤ r ^ 2 * ‖y t‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hf (y t)) 2
      simp only [Function.comp_apply] at h1
      linarith
  -- `‖Cx(t)‖² ≤ M V(x(t)) ≤ M V(x(0)) ≤ M‖P‖‖x(0)‖²`.
  have hCx (t : ℕ) : ‖toEuclideanLin S.C (x t)‖ ≤ c₃ * ‖x 0‖ := by
    have h := (hM (x t)).trans (mul_le_mul_of_nonneg_left
      ((hVmono t).trans (re_inner_le_norm_mul_sq P (x 0))) hM0)
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, hc₃, Real.sq_sqrt (by positivity)]
    linarith [show M * (‖P‖ * ‖x 0‖ ^ 2) = M * ‖P‖ * ‖x 0‖ ^ 2 by ring]
  -- `y(t) = C_K x(t) + D_K (f(y(t)) − Ky(t))`, with `‖D_K‖ < 1/r`.
  have hy (t : ℕ) : ‖y t‖ ≤ c₄ * ‖x 0‖ := by
    have hK := (LinearSystem.mem_behaviour.1 hbehK t).2
    simp only [LinearSystem.loopShift_C, Function.comp_apply, toLpLin_mul_same,
      LinearMap.comp_apply] at hK
    have h1 : ‖y t‖ ≤ ‖(1 - S.D * K)⁻¹‖ * ‖toEuclideanLin S.C (x t)‖ +
        ‖(S.loopShift K).D‖ * ‖f (y t) - toEuclideanLin K (y t)‖ :=
      calc ‖y t‖ = ‖toEuclideanLin (1 - S.D * K)⁻¹ (toEuclideanLin S.C (x t)) +
            toEuclideanLin (S.loopShift K).D (f (y t) - toEuclideanLin K (y t))‖ :=
            congrArg norm hK
        _ ≤ _ := norm_add_le _ _
        _ ≤ _ := add_le_add (norm_toEuclideanLin_apply_le _ _)
            (norm_toEuclideanLin_apply_le _ _)
    rw [hc₄, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left (hCx t) (norm_nonneg (1 - S.D * K)⁻¹),
      mul_le_mul_of_nonneg_left (hf (y t)) (norm_nonneg (S.loopShift K).D)]
  -- The state bound for `A_K`, with input `f ∘ y − Ky`.
  have hx (t : ℕ) : ‖x t‖ ≤ c * (1 + r * c₄) * ‖x 0‖ := by
    refine (hstate _ x y hbehK t).trans ?_
    calc _ ≤ c * 1 * ‖x 0‖ + c * (r * c₄ * ‖x 0‖) := by
          gcongr
          · exact pow_le_one₀ ha.1.le ha.2.le
          · refine Finset.sup'_le _ _ fun s _ ↦ ?_
            calc ‖f (y s) - toEuclideanLin K (y s)‖ ≤ r * ‖y s‖ := hf (y s)
              _ ≤ r * (c₄ * ‖x 0‖) := mul_le_mul_of_nonneg_left (hy s) hr.le
              _ = r * c₄ * ‖x 0‖ := by ring
      _ = c * (1 + r * c₄) * ‖x 0‖ := by ring
  have hc0 : 0 ≤ c * (1 + r * c₄) := by positivity
  exact fun t ↦ ⟨(hx t).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)),
    (hy t).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))⟩


/-- A Schur stable system whose input tends to `0` has state tending to `0`. The proof of
Proposition 4.2.1 (b) applies this to the loop-shifted system. -/
theorem LinearSystem.tendsto_state_of_schurStable (S : LinearSystem 𝕜 m n p)
    (hA : SchurStable S.A) {u : ℕ → EuclideanSpace 𝕜 (Fin m)}
    {x : ℕ → EuclideanSpace 𝕜 (Fin n)} {y : ℕ → EuclideanSpace 𝕜 (Fin p)}
    (h : (u, x, y) ∈ S.behaviour) (hu : Tendsto u atTop (𝓝 0)) : Tendsto x atTop (𝓝 0) := by
  obtain ⟨c, hc, a, ha, hstate⟩ := S.norm_state_le_of_schurStable hA
  rw [Metric.tendsto_atTop] at hu ⊢
  intro ε hε
  obtain ⟨T, hT⟩ := hu (ε / (2 * c)) (by positivity)
  -- From time `T` on, the input is small, and the trajectory from `T` is again a trajectory.
  have hshift : (fun t ↦ u (T + t), fun t ↦ x (T + t), fun t ↦ y (T + t)) ∈ S.behaviour := by
    refine LinearSystem.mem_behaviour.2 fun t ↦ ?_
    simp only [← add_assoc]
    exact LinearSystem.mem_behaviour.1 h (T + t)
  have hpow : Tendsto (fun t ↦ c * a ^ t * ‖x T‖) atTop (𝓝 0) := by
    simpa using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one ha.1.le ha.2).const_mul c).mul_const ‖x T‖
  obtain ⟨t₀, ht₀⟩ := Metric.tendsto_atTop.1 hpow (ε / 2) (by positivity)
  refine ⟨T + t₀, fun N hN ↦ ?_⟩
  obtain ⟨t, rfl⟩ : ∃ t, N = T + t := ⟨N - T, by omega⟩
  have h1 := hstate _ _ _ hshift t
  simp only [add_zero] at h1
  have h3 := ht₀ t (by omega)
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (mul_nonneg hc.le (pow_nonneg ha.1.le t)) (norm_nonneg _))] at h3
  have hce : c * (ε / (2 * c)) = ε / 2 := by
    field_simp
  rw [dist_zero_right]
  calc ‖x (T + t)‖ ≤ _ := h1
    _ ≤ c * a ^ t * ‖x T‖ + c * (ε / (2 * c)) := by
        gcongr
        refine Finset.sup'_le _ _ fun s _ ↦ ?_
        have := hT (T + s) (Nat.le_add_right T s)
        rw [dist_zero_right] at this
        exact this.le
    _ < ε / 2 + ε / 2 := by
        rw [hce]
        linarith
    _ = ε := add_halves ε

/-- Proposition 4.2.1 (b) from the certificate (pp. 44–45): if `p ≥ 1`, `f` is continuous,
`‖D^K‖ < 1/r` and `‖f(ξ) − Kξ‖ < r‖ξ‖` for all `ξ ≠ 0`, then `(A, B, C, D, f)` is globally
asymptotically stable. -/
theorem proposition421b : Proposition421b 𝕜 := by
  intro m n p S K r f hp hr hcert hfc hD hf
  have hKc : Continuous (toEuclideanLin K) := LinearMap.continuous_of_finiteDimensional _
  -- `f(0) = 0`: `p ≥ 1` gives nonzero vectors arbitrarily close to `0`.
  have hf0 : f 0 = 0 := by
    obtain ⟨e, he⟩ : ∃ e : EuclideanSpace 𝕜 (Fin p), e ≠ 0 :=
      ⟨_, EuclideanSpace.orthonormal_single.ne_zero ⟨0, Nat.pos_of_ne_zero hp⟩⟩
    have : Nontrivial (EuclideanSpace 𝕜 (Fin p)) := nontrivial_of_ne e 0 he
    have := Module.punctured_nhds_neBot 𝕜 (EuclideanSpace 𝕜 (Fin p)) 0
    have hg : Continuous fun ξ ↦ ‖f ξ - toEuclideanLin K ξ‖ - r * ‖ξ‖ := by fun_prop
    have h := le_of_tendsto (hg.continuousWithinAt (s := {0}ᶜ) (x := 0)).tendsto
      (eventually_nhdsWithin_of_forall fun ξ hξ ↦ (sub_neg.2 (hf ξ hξ)).le)
    simpa using h
  have hle (ξ : EuclideanSpace 𝕜 (Fin p)) : ‖f ξ - toEuclideanLin K ξ‖ ≤ r * ‖ξ‖ := by
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp [hf0]
    · exact (hf ξ hξ).le
  have hgs := proposition421a S K r f hr hcert hD hle
  refine ⟨hgs, fun x y hxy ↦ ?_⟩
  obtain ⟨c, -, hbound⟩ := hgs
  obtain ⟨P, hP, -, hV⟩ := hcert.exists_storage
  have hbeh : (f ∘ y, x, y) ∈ S.behaviour := hxy
  -- `y(t) → 0`: the ω-limit set of `y` (Lemma 2.4.2) is `{0}`.
  have hy : Tendsto y atTop (𝓝 0) := by
    have hbdd : Bornology.IsBounded (Set.range y) := by
      refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace 𝕜 (Fin p)))
        (r := c * ‖x 0‖)).subset ?_
      rintro _ ⟨t, rfl⟩
      simpa using (hbound x y hxy t).2
    obtain ⟨hne, hdist⟩ := nonempty_omegaLimitSet_and_tendsto_infDist hbdd
    have hΩ : omegaLimitSet y ⊆ {0} := by
      rintro ξ ⟨τ, hτ, hyτ⟩
      -- `V(x(t))` decreases to a limit, so `V(x(τₖ + 1)) − V(x(τₖ)) → 0`.
      have hstep (t : ℕ) :
          re ⟪x (t + 1), toEuclideanLin P (x (t + 1))⟫_𝕜 - re ⟪x t, toEuclideanLin P (x t)⟫_𝕜 ≤
            ‖f (y t) - toEuclideanLin K (y t)‖ ^ 2 - r ^ 2 * ‖y t‖ ^ 2 :=
        hV _ x y hbeh t
      have hanti : Antitone fun t ↦ re ⟪x t, toEuclideanLin P (x t)⟫_𝕜 :=
        antitone_nat_of_succ_le fun t ↦ by
          have h2 : ‖f (y t) - toEuclideanLin K (y t)‖ ^ 2 ≤ r ^ 2 * ‖y t‖ ^ 2 := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) (hle (y t)) 2
          linarith [hstep t]
      have hlim := tendsto_atTop_ciInf hanti ⟨0, by
        rintro _ ⟨t, rfl⟩
        exact (isPositive_toEuclideanLin_iff.mpr hP).re_inner_nonneg_right (x t)⟩
      have hd : Tendsto (fun k ↦ re ⟪x (τ k + 1), toEuclideanLin P (x (τ k + 1))⟫_𝕜 -
          re ⟪x (τ k), toEuclideanLin P (x (τ k))⟫_𝕜) atTop (𝓝 0) := by
        simpa using (hlim.comp ((tendsto_add_atTop_nat 1).comp hτ)).sub (hlim.comp hτ)
      have hgc : Continuous fun η ↦ ‖f η - toEuclideanLin K η‖ ^ 2 - r ^ 2 * ‖η‖ ^ 2 := by
        fun_prop
      have h0 : 0 ≤ ‖f ξ - toEuclideanLin K ξ‖ ^ 2 - r ^ 2 * ‖ξ‖ ^ 2 :=
        le_of_tendsto_of_tendsto' hd ((hgc.tendsto ξ).comp hyτ) fun k ↦ hstep (τ k)
      by_contra hξ
      have h2 := pow_lt_pow_left₀ (hf ξ hξ) (norm_nonneg _) two_ne_zero
      rw [mul_pow] at h2
      linarith
    rw [hne.subset_singleton_iff.1 hΩ] at hdist
    simp only [Metric.infDist_singleton] at hdist
    exact tendsto_iff_dist_tendsto_zero.2 hdist
  -- `x(t) → 0`: the loop-shifted system has Schur stable `A_K` and input `f(y) − Ky → 0`.
  have hu : Tendsto (fun t ↦ f (y t) - toEuclideanLin K (y t)) atTop (𝓝 0) := by
    have h := ((hfc.sub hKc).tendsto 0).comp hy
    simp only [Pi.sub_apply, map_zero, hf0, sub_zero] at h
    exact h
  exact ⟨(S.loopShift K).tendsto_state_of_schurStable hcert.schurStable
    ((S.mem_behaviour_loopShift_iff hcert.admissible _ x y).1 hbeh) hu, hy⟩

end LureStability
