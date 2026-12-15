module

public import LureStability.CircleCriterion
public import LureStability.Examples

/-!
# Examples 4.2.6–4.2.8

Examples 4.2.6–4.2.8 (p. 49) show that the conclusions of Proposition 4.2.1 cannot be
strengthened. All three use the system `(½, 1, 1, 0)` of Example 5.3.3 (`example533`), for which
`K = 0` and `r = ½` have a certificate (`example533_certificate`). Its Lur'e systems evolve by
`x(t + 1) = ½x(t) + f(x(t))`.

* Example 4.2.6: `f₁(ξ) := (½ + ε)ξ` leaves the sector by `ε`, and `|x(t)| = (1 + ε)ᵗ|x(0)|`, so
  the Lur'e system is not globally stable.
* Example 4.2.7: `f₂(ξ) := ½ξ` is on the boundary of the sector. Proposition 4.2.1 (a) gives global
  stability, but `x` is constant, so the Lur'e system is not globally asymptotically stable.
* Example 4.2.8: `f₃(ξ) := ξ(½ − |ξ|)` for `|ξ| < ½` and `f₃(ξ) := 0` otherwise, as corrected in
  Finding F8, satisfies `|f₃(ξ)| < ½|ξ|` for `ξ ≠ 0`. Proposition 4.2.1 (b) gives global
  asymptotic stability, but from `x(0) = ¼` the state follows `x(t + 1) = x(t)(1 − x(t))` and
  stays above `1/(4 + 2t)`. That rules out exponential decay. Lean writes `f₃` as
  `max(½ − |ξ|, 0) ξ`.
-/

@[expose] public section

open Filter Matrix Topology
open scoped Matrix.Norms.L2Operator

namespace LureStability

/-- The state equation of `(½, 1, 1, 0)`. -/
theorem example533_step (v w : EuclideanSpace ℝ (Fin 1)) :
    toEuclideanLin example533.A v + toEuclideanLin example533.B w = (1 / 2 : ℝ) • v + w := by
  simp [example533]

/-- The output equation of `(½, 1, 1, 0)`. -/
theorem example533_output (v w : EuclideanSpace ℝ (Fin 1)) :
    toEuclideanLin example533.C v + toEuclideanLin example533.D w = v := by
  simp [example533]

theorem norm_loopShift_D_example533 : ‖(example533.loopShift 0).D‖ < 1 / (1 / 2) := by
  simp [example533]

/-- The unit vector of `ℝ¹`. -/
noncomputable def e1 : EuclideanSpace ℝ (Fin 1) := !₂[1]

theorem norm_e1 : ‖e1‖ = 1 := by
  rw [norm_fin_one]
  simp [e1]

/-- A trajectory `t ↦ s(t)e₁` with `s(t + 1) = ½s(t) + g(s(t))` for a scalar map `g` with
`f(sξ) = g(s)ξ`. -/
theorem mem_lureBehaviour_example533 {f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {s : ℕ → ℝ} (h : ∀ t, s (t + 1) • e1 = (1 / 2 : ℝ) • (s t • e1) + f (s t • e1)) :
    ((fun t ↦ s t • e1), (fun t ↦ s t • e1)) ∈ example533.lureBehaviour f :=
  LinearSystem.mem_lureBehaviour.mpr fun t ↦ ⟨by rw [example533_step]; exact h t,
    (example533_output _ _).symm⟩

section Example426

/-- The nonlinearity of Example 4.2.6, `f₁(ξ) := (½ + ε)ξ`. -/
noncomputable def f426 (ε : ℝ) (ξ : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  (1 / 2 + ε) • ξ

/-- Example 4.2.6: for `ε > 0`, the Lur'e system `(½, 1, 1, 0, f₁)` is not globally stable. -/
theorem not_isGloballyStable_example426 {ε : ℝ} (hε : 0 < ε) :
    ¬ example533.IsGloballyStable (f426 ε) := by
  rintro ⟨c, -, hc⟩
  have hstep : ∀ t : ℕ, (1 + ε) ^ (t + 1) • e1 =
      (1 / 2 : ℝ) • ((1 + ε) ^ t • e1) + f426 ε ((1 + ε) ^ t • e1) := fun t ↦ by
    rw [f426, ← add_smul, smul_smul, pow_succ]
    congr 1
    ring
  have hmem := mem_lureBehaviour_example533 (s := fun t ↦ (1 + ε) ^ t) hstep
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt c (by linarith : (1 : ℝ) < 1 + ε)
  have h := (hc _ _ hmem t).1
  simp only [pow_zero, one_smul, norm_smul, norm_e1, mul_one,
    Real.norm_of_nonneg (pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + ε) t)] at h
  linarith

end Example426

section Example427

/-- The nonlinearity of Example 4.2.7, `f₂(ξ) := ½ξ`. -/
noncomputable def f427 (ξ : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  (1 / 2 : ℝ) • ξ

/-- Example 4.2.7: the Lur'e system `(½, 1, 1, 0, f₂)` is globally stable, by
Proposition 4.2.1 (a). -/
theorem isGloballyStable_example427 : example533.IsGloballyStable f427 :=
  proposition421a example533 0 (1 / 2) f427 (by norm_num) example533_certificate
    norm_loopShift_D_example533 fun ξ ↦ by
      rw [map_zero, LinearMap.zero_apply, sub_zero, f427, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- Example 4.2.7: the Lur'e system `(½, 1, 1, 0, f₂)` is not globally asymptotically stable, as
every state is an equilibrium. -/
theorem not_isGloballyAsymptoticallyStable_example427 :
    ¬ example533.IsGloballyAsymptoticallyStable f427 := by
  rintro ⟨-, h⟩
  have hstep : ∀ _ : ℕ, (1 : ℝ) • e1 = (1 / 2 : ℝ) • ((1 : ℝ) • e1) + f427 ((1 : ℝ) • e1) :=
    fun _ ↦ by
      rw [f427, ← add_smul]
      norm_num
  have hmem := mem_lureBehaviour_example533 (s := fun _ ↦ 1) hstep
  have h0 := tendsto_nhds_unique tendsto_const_nhds (h _ _ hmem).1
  rw [one_smul] at h0
  have := norm_e1
  rw [h0, norm_zero] at this
  exact zero_ne_one this

end Example427

section Example428

/-- The nonlinearity of Example 4.2.8 as corrected in Finding F8: `f₃(ξ) := ξ(½ − |ξ|)` for
`|ξ| < ½` and `f₃(ξ) := 0` otherwise, written as `max(½ − |ξ|, 0) ξ`. -/
noncomputable def f428 (ξ : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  max (1 / 2 - ‖ξ‖) 0 • ξ

theorem continuous_f428 : Continuous f428 :=
  ((continuous_const.sub continuous_norm).max continuous_const).smul continuous_id

theorem norm_f428_lt {ξ : EuclideanSpace ℝ (Fin 1)} (hξ : ξ ≠ 0) : ‖f428 ξ‖ < 1 / 2 * ‖ξ‖ := by
  have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  rw [f428, norm_smul, Real.norm_of_nonneg (le_max_right _ _)]
  exact mul_lt_mul_of_pos_right (max_lt (by linarith) (by norm_num)) hpos

/-- Example 4.2.8: the Lur'e system `(½, 1, 1, 0, f₃)` is globally asymptotically stable, by
Proposition 4.2.1 (b). -/
theorem isGloballyAsymptoticallyStable_example428 :
    example533.IsGloballyAsymptoticallyStable f428 :=
  proposition421b example533 0 (1 / 2) f428 one_ne_zero (by norm_num) example533_certificate
    continuous_f428 norm_loopShift_D_example533 fun ξ hξ ↦ by
      rw [map_zero, LinearMap.zero_apply, sub_zero]
      exact norm_f428_lt hξ

/-- Example 4.2.8: the Lur'e system `(½, 1, 1, 0, f₃)` is not globally exponentially stable.
From `x(0) = ¼`, `x(t + 1) = x(t)(1 − x(t))` and `x(t)(4 + 2t) ≥ 1`, while exponential
stability would give `x(t) ≤ c aᵗ/4` with `aᵗ(4 + 2t) → 0`. -/
theorem not_isGloballyExponentiallyStable_example428 :
    ¬ example533.IsGloballyExponentiallyStable f428 := by
  rintro ⟨-, c, -, a, ⟨ha0, ha1⟩, hb⟩
  obtain ⟨s, hs0, hss⟩ : ∃ s : ℕ → ℝ, s 0 = 1 / 4 ∧ ∀ t, s (t + 1) = s t - s t ^ 2 :=
    ⟨fun t ↦ Nat.rec (1 / 4) (fun _ x ↦ x - x ^ 2) t, rfl, fun _ ↦ rfl⟩
  -- `0 < s(t) ≤ ¼` and `s(t)(4 + 2t) ≥ 1`.
  have hinv : ∀ t : ℕ, 0 < s t ∧ s t ≤ 1 / 4 ∧ 1 ≤ s t * (4 + 2 * t) := by
    intro t
    induction t with
    | zero => rw [hs0]; norm_num
    | succ t ih =>
      obtain ⟨h0, h1, h2⟩ := ih
      rw [hss]
      push_cast
      refine ⟨by nlinarith, by nlinarith, ?_⟩
      nlinarith [mul_nonneg (sub_nonneg.mpr h2) (by linarith : (0 : ℝ) ≤ 1 - s t),
        mul_nonneg h0.le (by linarith : (0 : ℝ) ≤ 1 - 2 * s t)]
  have hnorm : ∀ t, ‖s t • e1‖ = s t := fun t ↦ by
    rw [norm_smul, norm_e1, mul_one, Real.norm_of_nonneg (hinv t).1.le]
  have hstep : ∀ t, s (t + 1) • e1 = (1 / 2 : ℝ) • (s t • e1) + f428 (s t • e1) := fun t ↦ by
    rw [f428, hnorm, max_eq_left (by linarith [(hinv t).2.1] : (0 : ℝ) ≤ 1 / 2 - s t),
      smul_smul, smul_smul, ← add_smul, hss]
    congr 1
    ring
  have hmem := mem_lureBehaviour_example533 hstep
  have hlim : Tendsto (fun t : ℕ ↦ c * (a ^ t + (t : ℝ) * a ^ t / 2)) atTop (𝓝 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one ha0.le ha1
    have h2 := tendsto_self_mul_const_pow_of_lt_one ha0.le ha1
    simpa using (h1.add (h2.div_const 2)).const_mul c
  obtain ⟨t, ht⟩ := (hlim.eventually (gt_mem_nhds one_pos)).exists
  have hst := (hb _ _ hmem t).1
  rw [hnorm, hnorm, hs0] at hst
  have h4 : (0 : ℝ) ≤ 4 + 2 * t := by positivity
  nlinarith [(hinv t).2.2, mul_le_mul_of_nonneg_right hst h4]

end Example428

end LureStability
