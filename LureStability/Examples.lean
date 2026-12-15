module

public import LureStability.BallConditionISS

/-!
# Examples 4.2.3 and 5.3.3: two hypotheses that cannot be dropped

Example 4.2.3 (p. 48) and Example 5.3.3 (p. 73) show that two hypotheses of the main results
cannot be dropped. Here each example is a family of Lur'e systems that meets every other
hypothesis of the result from the certificate, and in which the conclusion holds exactly when
the dropped hypothesis does.

* Example 4.2.3, with feedthrough `diag(0, d)` for `0 ≤ d ≤ 2`, satisfies the certificate with
  `K = 0` and `r = ½`, and `‖D^K‖ = d`; the thesis takes `d = 2`. With the thesis's
  `f(ξ) := diag(0, ½)ξ`, the Lur'e system is globally stable exactly when `‖D^K‖ < 1/r`
  (`isGloballyStable_example423_iff`). This `f` does not satisfy the strict inequality of
  Proposition 4.2.1 (b), as `‖f(ξ)‖ = ½‖ξ‖` for `ξ = (0, 1)`. The continuous
  `f(ξ) := (0, ½ min(1, |ξ₁|) ξ₂)` does, and with it the Lur'e system is globally
  asymptotically stable exactly when `‖D^K‖ < 1/r`
  (`isGloballyAsymptoticallyStable_example423_iff`).
* Example 5.3.3, the system `(½, 1, 1, 0)` with `f(ξ) := ½ξ − sgn(ξ) α(|ξ|)` for `α ∈ K` with
  `α(s) ≤ s/2`, satisfies the certificate with `K = 0` and `r = ½`, and the hypothesis of
  Theorem 5.3.1 with `α ∈ K` in place of `α ∈ K∞`. It is ISS exactly when `α ∈ K∞`
  (`isISS_example533_iff`), which is exactly when the hypothesis of Theorem 5.3.1 holds
  (`exists_isClassKInf_f533_iff`). The thesis's `α(s) := ½ − e^{−s}` is not of class `K`;
  with `α(s) := ½(1 − e^{−s})` from Finding F9 the system is not ISS (`not_isISS_example533`).

So Proposition 4.2.1 (a) and (b) without `‖D^K‖ < 1/r`, and Theorem 5.3.1 with `α ∈ K` in place
of `α ∈ K∞`, are false (`not_forall_isGloballyStable`,
`not_forall_isGloballyAsymptoticallyStable` and `not_forall_isISS`).

Components are indexed from `0` in Lean and from `1` in the thesis, so the thesis's `ξ₂` is
`ξ 1`.
-/

@[expose] public section

open Filter Matrix RCLike
open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator NNReal

namespace LureStability

/-! ### Example 4.2.3 -/

section Example423

variable {d : ℝ}

/-- The system of Example 4.2.3 with feedthrough `diag(0, d)`; the thesis takes `d = 2`. -/
noncomputable def example423 (d : ℝ) : LinearSystem ℝ 2 2 2 where
  A := !![0, -1; -1 / 2, 0]
  B := diagonal ![1, 0]
  C := diagonal ![1, 0]
  D := diagonal ![0, d]

/-- The nonlinearity of Example 4.2.3, `f(ξ) := diag(0, ½) ξ`. -/
noncomputable def f423 (ξ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[0, ξ 1 / 2]

/-- A continuous nonlinearity with `‖f(ξ)‖ < ½‖ξ‖` for `ξ ≠ 0`, for Proposition 4.2.1 (b):
`f(ξ) := (0, ½ min(1, |ξ₁|) ξ₂)`. -/
noncomputable def f423b (ξ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[0, min 1 |ξ 0| * ξ 1 / 2]

/-- The state matrix of Example 4.2.3 satisfies `A² = ½ I`. -/
theorem example423_A_sq : (example423 d).A ^ 2 = (1 / 2 : ℝ) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [example423, sq, mul_apply, Fin.sum_univ_two]

/-- The state matrix of Example 4.2.3 is Schur stable, as `A² = ½ I`. -/
theorem schurStable_example423_A (d : ℝ) : SchurStable (example423 d).A := by
  obtain ⟨A, hA⟩ : ∃ A, A = (example423 d).A := ⟨_, rfl⟩
  have hA2 : A ^ 2 = (1 / 2 : ℝ) • 1 := by
    rw [hA]
    exact example423_A_sq
  rw [← hA]
  have h34 : ∀ k : ℕ, (1 / 2 : ℝ) ^ k ≤ (3 / 4) ^ (2 * k) := fun k ↦ by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have hn : ∀ k : ℕ, ‖(1 / 2 : ℝ) ^ k‖ = (1 / 2) ^ k := fun k ↦ by
    rw [norm_pow, Real.norm_of_nonneg (by norm_num)]
  have hx : ∀ k : ℕ, (0 : ℝ) ≤ (3 / 4) ^ k := fun k ↦ by positivity
  have h1 := norm_nonneg (1 : Matrix (Fin 2) (Fin 2) ℝ)
  refine schurStable_iff_norm_pow_le.mpr ⟨2 * (‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ + ‖A‖) + 1,
    by positivity, 3 / 4, ⟨by norm_num, by norm_num⟩, fun t ↦ ?_⟩
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' t
  · rw [pow_mul A, hA2, smul_pow, one_pow, norm_smul, hn]
    nlinarith [mul_le_mul_of_nonneg_right (h34 k) h1, mul_nonneg (hx (2 * k)) h1,
      mul_nonneg (hx (2 * k)) (norm_nonneg A), hx (2 * k)]
  · rw [pow_succ A, pow_mul A, hA2, smul_pow, one_pow, smul_mul_assoc, one_mul, norm_smul, hn,
      pow_succ (3 / 4 : ℝ)]
    nlinarith [mul_le_mul_of_nonneg_right (h34 k) (norm_nonneg A), mul_nonneg (hx (2 * k)) h1,
      mul_nonneg (hx (2 * k)) (norm_nonneg A), hx (2 * k)]

/-- Example 4.2.3 satisfies the certificate with `K = 0`, `r = ½` and `P = diag(½, 1)` when
`|d| ≤ 2`: along every trajectory, `‖u‖² − ¼‖y‖² − (V(x(t + 1)) − V(x(t)))` is
`½(u₁ + x₂)² + (1 − d²/4) u₂²`, evaluated at time `t`. -/
theorem example423_certificate (hd : |d| ≤ 2) : (example423 d).Certificate 0 (1 / 2) where
  admissible := by simp [mem_admissibleFeedback]
  schurStable := by simpa using schurStable_example423_A d
  exists_storage := by
    refine ⟨diagonal ![1 / 2, 1], posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num,
      fun v hv ↦ ?_, fun u x y h t ↦ ?_⟩
    · rw [LinearMap.mem_ker] at hv ⊢
      have h0 : v 0 = 0 := by
        simpa [toLpLin_apply, mulVec_diagonal] using
          congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hv
      ext i
      fin_cases i <;> simp [example423, toLpLin_apply, mulVec_diagonal, h0]
    · obtain ⟨hx, hy⟩ := LinearSystem.mem_behaviour.mp h t
      obtain ⟨hd1, hd2⟩ := abs_le.mp hd
      rw [hx, hy]
      simp [example423, toLpLin_apply, mulVec_diagonal, PiLp.inner_apply, Fin.sum_univ_two,
        EuclideanSpace.real_norm_sq_eq, dotProduct, vecHead, vecTail]
      nlinarith [sq_nonneg (u t 0 + x t 1), mul_nonneg (mul_nonneg (by linarith : 0 ≤ 2 - d)
        (by linarith : 0 ≤ 2 + d)) (sq_nonneg (u t 1))]

/-- The feedthrough of Example 4.2.3 after the loop shift by `K = 0` has norm `|d|`. -/
theorem norm_loopShift_D_example423 (d : ℝ) : ‖((example423 d).loopShift 0).D‖ = |d| := by
  simp only [LinearSystem.loopShift_D, mul_zero, sub_zero, inv_one, one_mul, example423,
    l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg d)).mpr fun i ↦ ?_) ?_
  · fin_cases i <;> simp
  · simpa using norm_le_pi_norm (![0, d] : Fin 2 → ℝ) 1

/-- The nonlinearity of Example 4.2.3 satisfies `‖f(ξ)‖ ≤ ½‖ξ‖`. -/
theorem norm_f423_sub_le (ξ : EuclideanSpace ℝ (Fin 2)) :
    ‖f423 ξ - toEuclideanLin 0 ξ‖ ≤ 1 / 2 * ‖ξ‖ := by
  simp only [map_zero, LinearMap.zero_apply, sub_zero]
  have h1 : ‖f423 ξ‖ ^ 2 = (ξ 1 / 2) ^ 2 := by
    simp [f423, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have h2 : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, h1, h2]
  nlinarith [sq_nonneg (ξ 0)]

theorem continuous_f423b : Continuous f423b := by
  unfold f423b
  fun_prop

/-- The nonlinearity `f423b` satisfies `‖f(ξ)‖ < ½‖ξ‖` for `ξ ≠ 0`. -/
theorem norm_f423b_sub_lt {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ≠ 0) :
    ‖f423b ξ - toEuclideanLin 0 ξ‖ < 1 / 2 * ‖ξ‖ := by
  simp only [map_zero, LinearMap.zero_apply, sub_zero]
  have h1 : ‖f423b ξ‖ ^ 2 = (min 1 |ξ 0| * ξ 1 / 2) ^ 2 := by
    simp [f423b, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have h2 : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  refine (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, h1, h2]
  have hm0 : 0 ≤ min 1 |ξ 0| := le_min zero_le_one (abs_nonneg _)
  have hm : min 1 |ξ 0| ^ 2 * ξ 1 ^ 2 ≤ ξ 1 ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hm0 (min_le_left _ _))
  rcases eq_or_ne (ξ 0) 0 with h0 | h0
  · have h1' : ξ 1 ≠ 0 := fun h1' ↦ hξ (by ext i; fin_cases i <;> simp [h0, h1'])
    rw [h0, abs_zero, min_eq_right zero_le_one]
    nlinarith [sq_pos_of_ne_zero h1']
  · nlinarith [sq_pos_of_ne_zero h0]

/-- Example 4.2.3 for Proposition 4.2.1 (a): with `f(ξ) := diag(0, ½)ξ`, `K = 0`, `r = ½` and
`0 ≤ d ≤ 2`, the Lur'e system is globally stable exactly when `‖D^K‖ < 1/r`. For `d = 2`,
`x ≡ 0` and `y ≡ (0, 1)` is a trajectory. -/
theorem isGloballyStable_example423_iff (hd0 : 0 ≤ d) (hd2 : d ≤ 2) :
    (example423 d).IsGloballyStable f423 ↔ ‖((example423 d).loopShift 0).D‖ < 1 / (1 / 2) := by
  refine ⟨fun hGS ↦ ?_, fun hD ↦ proposition421a (example423 d) 0 (1 / 2) f423 (by norm_num)
    (example423_certificate (by rwa [abs_of_nonneg hd0])) hD norm_f423_sub_le⟩
  rw [norm_loopShift_D_example423, abs_of_nonneg hd0]
  refine lt_of_le_of_ne (by norm_num [hd2]) fun hd ↦ ?_
  obtain rfl : d = 2 := by
    norm_num at hd
    exact hd
  obtain ⟨c, -, hc⟩ := hGS
  have hmem : ((fun _ ↦ 0 : ℕ → EuclideanSpace ℝ (Fin 2)),
      (fun _ ↦ !₂[0, 1] : ℕ → EuclideanSpace ℝ (Fin 2))) ∈ (example423 2).lureBehaviour f423 := by
    refine LinearSystem.mem_lureBehaviour.mpr fun t ↦ ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;>
      norm_num [example423, f423, toLpLin_apply, mulVec_diagonal]
  have h := (hc _ _ hmem 0).2
  have h1 : (1 : ℝ) ≤ ‖(!₂[0, 1] : EuclideanSpace ℝ (Fin 2))‖ := by
    simpa using PiLp.norm_apply_le (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) 1
  simp only [norm_zero, mul_zero] at h
  linarith

/-- Example 4.2.3 for Proposition 4.2.1 (b): with the continuous
`f(ξ) := (0, ½ min(1, |ξ₁|) ξ₂)`, `K = 0`, `r = ½` and `0 ≤ d ≤ 2`, the Lur'e system is globally
asymptotically stable exactly when `‖D^K‖ < 1/r`. For `d = 2` and `x(0) = (1, 0)`, the output
equation leaves `y(0)₂` free. -/
theorem isGloballyAsymptoticallyStable_example423_iff (hd0 : 0 ≤ d) (hd2 : d ≤ 2) :
    (example423 d).IsGloballyAsymptoticallyStable f423b ↔
      ‖((example423 d).loopShift 0).D‖ < 1 / (1 / 2) := by
  refine ⟨fun hGAS ↦ ?_, fun hD ↦ proposition421b (example423 d) 0 (1 / 2) f423b two_ne_zero
    (by norm_num) (example423_certificate (by rwa [abs_of_nonneg hd0])) continuous_f423b hD
    fun _ hξ ↦ norm_f423b_sub_lt hξ⟩
  rw [norm_loopShift_D_example423, abs_of_nonneg hd0]
  refine lt_of_le_of_ne (by norm_num [hd2]) fun hd ↦ ?_
  obtain rfl : d = 2 := by
    norm_num at hd
    exact hd
  obtain ⟨⟨c, hc0, hc⟩, -⟩ := hGAS
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = c * ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ + 1 := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℕ → EuclideanSpace ℝ (Fin 2),
      x = fun t ↦ toEuclideanLin ((example423 2).A ^ t) !₂[1, 0] := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℕ → EuclideanSpace ℝ (Fin 2),
      y = fun t ↦ !₂[x t 0, if t = 0 then M else 0] := ⟨_, rfl⟩
  have hx0 : x 0 = !₂[1, 0] := by simp [hx]
  have hx00 : x 0 0 = 1 := by simp [hx0]
  have hB : ∀ v, toEuclideanLin (example423 2).B (f423b v) = 0 := fun v ↦ by
    ext i
    fin_cases i <;> simp [example423, f423b, toLpLin_apply, mulVec_diagonal]
  have hCD : ∀ t, toEuclideanLin (example423 2).C (x t) +
      toEuclideanLin (example423 2).D (f423b (y t)) =
        !₂[x t 0, 2 * (min 1 |x t 0| * (if t = 0 then M else 0) / 2)] := fun t ↦ by
    ext i
    fin_cases i <;> simp [hy, example423, f423b, toLpLin_apply, mulVec_diagonal]
  have hmem : (x, y) ∈ (example423 2).lureBehaviour f423b := by
    refine LinearSystem.mem_lureBehaviour.mpr fun t ↦ ⟨?_, ?_⟩
    · rw [hB, add_zero, hx]
      simp only [pow_succ', toLpLin_mul_same, LinearMap.comp_apply]
    · have h2 : 2 * (min 1 |x t 0| * (if t = 0 then M else 0) / 2) = if t = 0 then M else 0 := by
        split_ifs with ht
        · subst ht
          rw [hx00, abs_one, min_self, one_mul]
          ring
        · simp
      rw [hCD, h2, hy]
  have h := (hc x y hmem 0).2
  have h1 := PiLp.norm_apply_le (y 0) 1
  have hy01 : y 0 1 = M := by simp [hy]
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact add_nonneg (mul_nonneg hc0.le (norm_nonneg _)) zero_le_one
  rw [hy01, Real.norm_of_nonneg hM0] at h1
  rw [hx0] at h
  linarith

/-- Proposition 4.2.1 (a) from the certificate is false without `‖D^K‖ < 1/r`. -/
theorem not_forall_isGloballyStable :
    ¬ ∀ ⦃m n p : ℕ⦄ (S : LinearSystem ℝ m n p) (K : Matrix (Fin m) (Fin p) ℝ) (r : ℝ)
      (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m)),
      0 < r → S.Certificate K r → (∀ ξ, ‖f ξ - toEuclideanLin K ξ‖ ≤ r * ‖ξ‖) →
      S.IsGloballyStable f := fun h ↦ by
  have := h (example423 2) 0 (1 / 2) f423 (by norm_num) (example423_certificate (by norm_num))
    norm_f423_sub_le
  rw [isGloballyStable_example423_iff (by norm_num) le_rfl, norm_loopShift_D_example423] at this
  norm_num at this

/-- Proposition 4.2.1 (b) from the certificate is false without `‖D^K‖ < 1/r`. -/
theorem not_forall_isGloballyAsymptoticallyStable :
    ¬ ∀ ⦃m n p : ℕ⦄ (S : LinearSystem ℝ m n p) (K : Matrix (Fin m) (Fin p) ℝ) (r : ℝ)
      (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m)),
      p ≠ 0 → 0 < r → S.Certificate K r → Continuous f →
      (∀ ξ, ξ ≠ 0 → ‖f ξ - toEuclideanLin K ξ‖ < r * ‖ξ‖) →
      S.IsGloballyAsymptoticallyStable f := fun h ↦ by
  have := h (example423 2) 0 (1 / 2) f423b two_ne_zero (by norm_num)
    (example423_certificate (by norm_num)) continuous_f423b fun _ hξ ↦ norm_f423b_sub_lt hξ
  rw [isGloballyAsymptoticallyStable_example423_iff (by norm_num) le_rfl,
    norm_loopShift_D_example423] at this
  norm_num at this

end Example423

/-! ### Example 5.3.3 -/

section Example533

variable {α : ℝ≥0 → ℝ≥0}

/-- The system `(½, 1, 1, 0) ∈ Σ(1, 1, 1; ℝ)` of Example 5.3.3. -/
noncomputable def example533 : LinearSystem ℝ 1 1 1 where
  A := (1 / 2 : ℝ) • 1
  B := 1
  C := 1
  D := 0

/-- The nonlinearity of Example 5.3.3, `f(ξ) := ½ξ − sgn(ξ) α(|ξ|)`, written as
`f(ξ) = ½ξ − (α(‖ξ‖)/‖ξ‖) ξ`. -/
noncomputable def f533 (α : ℝ≥0 → ℝ≥0) (ξ : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  (1 / 2 : ℝ) • ξ - ((α ‖ξ‖₊ : ℝ) / ‖ξ‖) • ξ

/-- The comparison function of Example 5.3.3 as corrected in Finding F9,
`α(s) := ½(1 − e^{−s})`. -/
noncomputable def alpha533 (s : ℝ≥0) : ℝ≥0 :=
  ⟨(1 - Real.exp (-s)) / 2, div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr s.coe_nonneg))) zero_le_two⟩

/-- In one dimension, `‖ξ‖ = |ξ₁|`. -/
theorem norm_fin_one (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs]

/-- The state matrix `½` of Example 5.3.3 is Schur stable. -/
theorem schurStable_example533_A : SchurStable example533.A := by
  have hn := norm_nonneg (1 : Matrix (Fin 1) (Fin 1) ℝ)
  refine schurStable_iff_norm_pow_le.mpr ⟨‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ + 1, by positivity,
    1 / 2, ⟨by norm_num, by norm_num⟩, fun t ↦ ?_⟩
  rw [show example533.A = (1 / 2 : ℝ) • 1 from rfl, smul_pow, one_pow, norm_smul, norm_pow,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) t]

theorem example533_detectable : example533.Detectable :=
  LinearSystem.detectable_iff.mpr ⟨0, by simpa using schurStable_example533_A⟩

/-- Example 5.3.3 satisfies the certificate with `K = 0`, `r = ½` and `P = ½`: along every
trajectory, `‖u‖² − ¼‖y‖² − (V(x(t + 1)) − V(x(t)))` is `½(u − x/2)²`, evaluated at time `t`. -/
theorem example533_certificate : example533.Certificate 0 (1 / 2) where
  admissible := by simp [mem_admissibleFeedback]
  schurStable := by simpa using schurStable_example533_A
  exists_storage := by
    refine ⟨(1 / 2 : ℝ) • 1, PosSemidef.one.smul (by norm_num), fun v hv ↦ ?_,
      fun u x y h t ↦ ?_⟩
    · rw [LinearMap.mem_ker] at hv ⊢
      simpa [example533] using hv
    · obtain ⟨hx, hy⟩ := LinearSystem.mem_behaviour.mp h t
      rw [hx, hy]
      simp [example533, PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq]
      nlinarith [sq_nonneg (u t 0 - x t 0 / 2)]

/-- For `α ∈ K` with `α(s) ≤ s/2`, `‖f(ξ)‖ = ½‖ξ‖ − α(‖ξ‖)`. -/
theorem norm_f533 (hα : IsClassK α) (hle : ∀ s, α s ≤ s / 2) (ξ : EuclideanSpace ℝ (Fin 1)) :
    ‖f533 α ξ‖ = 1 / 2 * ‖ξ‖ - α ‖ξ‖₊ := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [f533, hα.map_zero]
  have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hαle : (α ‖ξ‖₊ : ℝ) ≤ ‖ξ‖ / 2 := by exact_mod_cast hle ‖ξ‖₊
  rw [f533, ← sub_smul, norm_smul, Real.norm_of_nonneg, sub_mul, div_mul_cancel₀ _ hpos.ne']
  rw [sub_nonneg, div_le_iff₀ hpos]
  linarith

/-- For `α ∈ K` with `α(s) ≤ s/2`, the nonlinearity of Example 5.3.3 satisfies the hypothesis of
Theorem 5.3.1 with this `α`. -/
theorem norm_f533_sub_le (hα : IsClassK α) (hle : ∀ s, α s ≤ s / 2)
    (ξ : EuclideanSpace ℝ (Fin 1)) : ‖f533 α ξ - toEuclideanLin 0 ξ‖ ≤ 1 / 2 * ‖ξ‖ - α ‖ξ‖₊ := by
  simp only [map_zero, LinearMap.zero_apply, sub_zero]
  exact (norm_f533 hα hle ξ).le

/-- Example 5.3.3: for `α ∈ K` with `α(s) ≤ s/2`, the hypothesis of Theorem 5.3.1 holds for
`f(ξ) := ½ξ − sgn(ξ) α(|ξ|)`, `K = 0` and `r = ½` exactly when `α ∈ K∞`. -/
theorem exists_isClassKInf_f533_iff (hα : IsClassK α) (hle : ∀ s, α s ≤ s / 2) :
    (∃ α₁ : ℝ≥0 → ℝ≥0, IsClassKInf α₁ ∧
      ∀ ξ, ‖f533 α ξ - toEuclideanLin 0 ξ‖ ≤ 1 / 2 * ‖ξ‖ - α₁ ‖ξ‖₊) ↔ IsClassKInf α := by
  refine ⟨fun ⟨α₁, hα₁, h⟩ ↦ ⟨hα, tendsto_atTop_mono (fun s ↦ ?_) hα₁.tendsto_atTop⟩,
    fun h ↦ ⟨α, h, norm_f533_sub_le hα hle⟩⟩
  have hs : ‖(!₂[(s : ℝ)] : EuclideanSpace ℝ (Fin 1))‖₊ = s :=
    NNReal.eq (by rw [coe_nnNorm, norm_fin_one]; simp)
  have := h !₂[(s : ℝ)]
  rw [map_zero, LinearMap.zero_apply, sub_zero, norm_f533 hα hle, hs] at this
  exact_mod_cast (by linarith : (α₁ s : ℝ) ≤ α s)

/-- Example 5.3.3: for `α ∈ K` with `α(s) ≤ s/2`, the Lur'e system `(½, 1, 1, 0, f)` with
`f(ξ) := ½ξ − sgn(ξ) α(|ξ|)` is ISS exactly when `α ∈ K∞`. If `α < L`, the disturbance
`d ≡ L + 1` from `x(0) = 0` gives `x(t + 1) ≥ x(t) + 1`. -/
theorem isISS_example533_iff (hα : IsClassK α) (hle : ∀ s, α s ≤ s / 2) :
    example533.IsISS (f533 α) ↔ IsClassKInf α := by
  refine ⟨fun hISS ↦ ?_, fun h ↦ theorem531 example533 0 (1 / 2) (f533 α) (by norm_num)
    example533_detectable example533_certificate ⟨α, h, norm_f533_sub_le hα hle⟩⟩
  by_contra hninf
  obtain ⟨L, hL⟩ : ∃ L : ℝ≥0, ∀ s, α s < L := by
    have hnt : ¬ Tendsto α atTop atTop := fun ht ↦ hninf ⟨hα, ht⟩
    rw [tendsto_atTop_atTop_iff_of_monotone hα.strictMono.monotone] at hnt
    push Not at hnt
    exact hnt
  obtain ⟨β, γ, hβ, -, h⟩ := hISS
  obtain ⟨dv, hdv⟩ : ∃ dv : EuclideanSpace ℝ (Fin 1), dv = !₂[(L : ℝ) + 1] := ⟨_, rfl⟩
  obtain ⟨x, hx0, hxs⟩ : ∃ x : ℕ → EuclideanSpace ℝ (Fin 1), x 0 = 0 ∧ ∀ t, x (t + 1) =
      toEuclideanLin example533.A (x t) + toEuclideanLin example533.B (f533 α (x t) + dv) :=
    ⟨fun t ↦ Nat.rec 0 (fun _ xs ↦ toEuclideanLin example533.A xs +
      toEuclideanLin example533.B (f533 α xs + dv)) t, rfl, fun _ ↦ rfl⟩
  have hmem : ((fun _ ↦ dv), x, x) ∈ example533.disturbedBehaviour (f533 α) := by
    refine LinearSystem.mem_disturbedBehaviour.mpr fun t ↦ ⟨hxs t, ?_⟩
    simp [example533]
  have hstep : ∀ v : EuclideanSpace ℝ (Fin 1), 0 ≤ v 0 → v 0 + 1 ≤
      (toEuclideanLin example533.A v + toEuclideanLin example533.B (f533 α v + dv)) 0 := by
    intro v hv
    have hnv : ‖v‖ = v 0 := by rw [norm_fin_one, abs_of_nonneg hv]
    have hk : (α ‖v‖₊ : ℝ) / ‖v‖ * v 0 ≤ α ‖v‖₊ := by
      rcases hv.eq_or_lt with h0 | h0
      · rw [← h0, mul_zero]
        exact NNReal.coe_nonneg _
      · have hpos : 0 < ‖v‖ := by
          rw [hnv]
          exact h0
        rw [← hnv, div_mul_cancel₀ _ hpos.ne']
    have hL' : (α ‖v‖₊ : ℝ) < L := by exact_mod_cast hL _
    have hc : (toEuclideanLin example533.A v + toEuclideanLin example533.B (f533 α v + dv)) 0 =
        1 / 2 * v 0 + (1 / 2 * v 0 - (α ‖v‖₊ : ℝ) / ‖v‖ * v 0 + ((L : ℝ) + 1)) := by
      simp [example533, f533, hdv]
    rw [hc]
    linarith
  have hgrow : ∀ t : ℕ, (t : ℝ) ≤ x t 0 := by
    intro t
    induction t with
    | zero => simp [hx0]
    | succ t ih =>
      rw [hxs]
      push_cast
      linarith [hstep (x t) ((Nat.cast_nonneg t).trans ih)]
  have hbdd : BddAbove (Set.range fun _ : ℕ ↦ ‖dv‖₊) :=
    ⟨‖dv‖₊, by
      rintro _ ⟨_, rfl⟩
      exact le_rfl⟩
  have hb := h _ x x hmem hbdd
  obtain ⟨t, ht⟩ := exists_nat_gt (γ ‖dv‖₊ : ℝ)
  have hβ0 : β 0 t = 0 := (hβ.isClassK t).map_zero
  have h1 : (‖x t‖₊ : ℝ) ≤ γ ‖dv‖₊ := by
    have := hb t
    simp only [hx0, nnNorm_zero, hβ0, zero_add, ciSup_const] at this
    exact_mod_cast this
  have h2 : x t 0 ≤ ‖x t‖ := by
    rw [norm_fin_one]
    exact le_abs_self _
  rw [coe_nnNorm] at h1
  linarith [hgrow t]

theorem coe_alpha533 (s : ℝ≥0) : (alpha533 s : ℝ) = (1 - Real.exp (-s)) / 2 :=
  rfl

theorem isClassK_alpha533 : IsClassK alpha533 where
  continuous := by
    apply Continuous.subtype_mk
    fun_prop
  strictMono := by
    intro s t hst
    rw [← NNReal.coe_lt_coe, coe_alpha533, coe_alpha533]
    have := Real.exp_lt_exp.mpr (neg_lt_neg (NNReal.coe_lt_coe.mpr hst))
    linarith
  map_zero := by
    ext
    rw [coe_alpha533]
    simp

theorem alpha533_le_half (s : ℝ≥0) : alpha533 s ≤ s / 2 := by
  rw [← NNReal.coe_le_coe, coe_alpha533]
  push_cast
  linarith [Real.add_one_le_exp (-(s : ℝ))]

/-- `α(s) := ½(1 − e^{−s})` is bounded by `½`, so it is not of class `K∞`. -/
theorem not_isClassKInf_alpha533 : ¬ IsClassKInf alpha533 := fun h ↦ by
  obtain ⟨s, hs⟩ := (h.tendsto_atTop.eventually_ge_atTop (1 / 2)).exists
  rw [← NNReal.coe_le_coe, coe_alpha533] at hs
  push_cast at hs
  linarith [Real.exp_pos (-(s : ℝ))]

/-- Example 5.3.3 with `α(s) := ½(1 − e^{−s})` from Finding F9: the Lur'e system is not ISS. -/
theorem not_isISS_example533 : ¬ example533.IsISS (f533 alpha533) := fun h ↦
  not_isClassKInf_alpha533 ((isISS_example533_iff isClassK_alpha533 alpha533_le_half).mp h)

/-- Theorem 5.3.1 from the certificate is false with `α ∈ K` in place of `α ∈ K∞`. -/
theorem not_forall_isISS :
    ¬ ∀ ⦃m n p : ℕ⦄ (S : LinearSystem ℝ m n p) (K : Matrix (Fin m) (Fin p) ℝ) (r : ℝ)
      (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m)),
      0 < r → S.Detectable → S.Certificate K r →
      (∃ α : ℝ≥0 → ℝ≥0, IsClassK α ∧ ∀ ξ, ‖f ξ - toEuclideanLin K ξ‖ ≤ r * ‖ξ‖ - α ‖ξ‖₊) →
      S.IsISS f := fun h ↦
  not_isISS_example533 (h example533 0 (1 / 2) (f533 alpha533) (by norm_num)
    example533_detectable example533_certificate
    ⟨alpha533, isClassK_alpha533, norm_f533_sub_le isClassK_alpha533 alpha533_le_half⟩)

end Example533

end LureStability
