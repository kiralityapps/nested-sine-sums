import Mathlib
/-! # The nested sine sum, part 1: the classical sums `s_n` and their size -/
open Real Finset
noncomputable section
namespace SineSum

/-- `s_n(t) = ∑_{k=1}^n sin(kt)/k` -/
def s (n : ℕ) (t : ℝ) : ℝ := ∑ k ∈ range n, sin (((k : ℝ) + 1) * t) / ((k : ℝ) + 1)
/-- `S_n(x) = ∑_{k=1}^n sin(sin kx)/k` -/
def S (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ range n, sin (sin (((k : ℝ) + 1) * x)) / ((k : ℝ) + 1)
/-- `L(x) = sin x (1 + cos x)` -/
def L (x : ℝ) : ℝ := sin x * (1 + cos x)
/-- The bound for `|s_n|`. -/
def B : ℝ := 27245 / 10000

theorem s_neg (n : ℕ) (t : ℝ) : s n (-t) = -s n t := by
  simp only [s, mul_neg, sin_neg, neg_div, sum_neg_distrib]
theorem s_zero (n : ℕ) : s n 0 = 0 := by simp [s]
theorem s_pi (n : ℕ) : s n π = 0 := by
  refine sum_eq_zero fun k _ => ?_
  have := Real.sin_nat_mul_pi (k + 1)
  push_cast at this
  rw [this, zero_div]
theorem s_add_int (n : ℕ) (t : ℝ) (z : ℤ) : s n (t + z * (2 * π)) = s n t := by
  refine sum_congr rfl fun k _ => ?_
  have h : ((k : ℝ) + 1) * (t + z * (2 * π)) = ((k : ℝ) + 1) * t + (((k + 1 : ℤ) * z : ℤ) : ℝ) * (2 * π) := by
    push_cast; ring
  rw [h, Real.sin_add_int_mul_two_pi]

theorem hasDerivAt_s (n : ℕ) (t : ℝ) : HasDerivAt (s n) (∑ k ∈ range n, cos (((k : ℝ) + 1) * t)) t := by
  unfold s
  refine HasDerivAt.fun_sum fun k _ => ?_
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  have h := (((hasDerivAt_id t).const_mul ((k : ℝ) + 1)).sin).div_const ((k : ℝ) + 1)
  refine h.congr_deriv ?_
  simp only [id]
  field_simp

theorem dirichlet (n : ℕ) (t : ℝ) :
    2 * sin (t / 2) * ∑ k ∈ range n, cos (((k : ℝ) + 1) * t) = sin (((n : ℝ) + 1 / 2) * t) - sin (t / 2) := by
  induction n with
  | zero => simp only [range_zero, sum_empty, mul_zero, Nat.cast_zero, zero_add]; rw [show (1 / 2 : ℝ) * t = t / 2 by ring, sub_self]
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    have h := Real.sin_sub_sin (((n : ℝ) + 1 + 1 / 2) * t) (((n : ℝ) + 1 / 2) * t)
    rw [show (((n : ℝ) + 1 + 1 / 2) * t - ((n : ℝ) + 1 / 2) * t) / 2 = t / 2 by ring,
      show (((n : ℝ) + 1 + 1 / 2) * t + ((n : ℝ) + 1 / 2) * t) / 2 = ((n : ℝ) + 1) * t by ring] at h
    push_cast
    linarith

theorem cos_Npi (n : ℕ) : cos (((n : ℝ) + 1 / 2) * π) = 0 := by
  rw [show ((n : ℝ) + 1 / 2) * π = n * π + π / 2 by ring, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]
theorem sin_Npi (n : ℕ) : sin (((n : ℝ) + 1 / 2) * π) = (-1) ^ n := by
  rw [show ((n : ℝ) + 1 / 2) * π = n * π + π / 2 by ring, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]

/-- `s_n(t)` is close to `(π - t)/2`. -/
theorem s_est (n : ℕ) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ π) :
    |s n t - (π - t) / 2| ≤ 1 / ((n : ℝ) + 1 / 2) * (1 / sin (t / 2) - 1 / 2) := by
  set N : ℝ := (n : ℝ) + 1 / 2 with hN
  have hNp : 0 < N := by positivity
  have sp : ∀ u ∈ Set.Icc t π, 0 < sin (u / 2) := fun u hu =>
    sin_pos_of_pos_of_lt_pi (by linarith [hu.1]) (by linarith [hu.2, pi_pos])
  have cp : ∀ u ∈ Set.Icc t π, 0 ≤ cos (u / 2) := fun u hu =>
    cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hu.1, pi_pos]) (by linarith [hu.2])
  -- the main function, with sign ε
  have key : ∀ ε : ℝ, |ε| = 1 → 1 / (2 * N) ≤
      ε * (s n t - (π - t) / 2 + cos (N * t) / (2 * N * sin (t / 2))) + 1 / (2 * N * sin (t / 2)) := by
    intro ε hε
    let F : ℝ → ℝ := fun u => ε * (s n u - (π - u) / 2 + cos (N * u) / (2 * N * sin (u / 2))) + 1 / (2 * N * sin (u / 2))
    let F' : ℝ → ℝ := fun u => -(1 + ε * cos (N * u)) * cos (u / 2) / (4 * N * sin (u / 2) ^ 2)
    have hd : ∀ u ∈ Set.Icc t π, HasDerivAt F (F' u) u := by
      intro u hu
      have hs := (sp u hu).ne'
      have e1 : HasDerivAt (fun u : ℝ => sin (u / 2)) (cos (u / 2) * (1 / 2)) u :=
        ((hasDerivAt_id u).div_const 2).sin
      have e2 : HasDerivAt (fun u : ℝ => cos (N * u)) (-sin (N * u) * N) u := by
        simpa using ((hasDerivAt_id u).const_mul N).cos
      have e3 : HasDerivAt (fun u : ℝ => (π - u) / 2) (-1 / 2) u := by
        simpa using ((hasDerivAt_id u).const_sub π).div_const 2
      have e4 := e1.const_mul (2 * N)
      have hne : 2 * N * sin (u / 2) ≠ 0 := by positivity
      have e5 := ((((hasDerivAt_s n u).sub e3).add (e2.div e4 hne)).const_mul ε).add
        ((hasDerivAt_const u (1 : ℝ)).div e4 hne)
      refine e5.congr_deriv ?_
      have hD := dirichlet n u
      rw [← hN] at hD
      have hD' : ∑ k ∈ range n, cos (((k : ℝ) + 1) * u) = (sin (N * u) - sin (u / 2)) / (2 * sin (u / 2)) := by
        rw [eq_div_iff (by positivity)]; linarith
      simp only [F']
      rw [hD']
      field_simp
      ring
    have ha : AntitoneOn F (Set.Icc t π) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := F') (convex_Icc t π)
        (fun u hu => (hd u hu).continuousAt.continuousWithinAt) ?_ ?_
      · intro u hu
        exact (hd u (interior_subset hu)).hasDerivWithinAt
      · intro u hu
        have hu' := interior_subset hu
        have hc := cp u hu'
        have h2 : 0 ≤ 1 + ε * cos (N * u) := by
          have : |ε * cos (N * u)| ≤ 1 := by rw [abs_mul, hε, one_mul]; exact abs_cos_le_one _
          linarith [(abs_le.1 this).1]
        have := sp u hu'
        simp only [F']
        apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
        nlinarith [mul_nonneg h2 hc]
    have h := ha (Set.left_mem_Icc.2 h1) (Set.right_mem_Icc.2 h1) h1
    have e : F π = 1 / (2 * N) := by
      simp only [F]
      rw [s_pi, show cos (N * π) = 0 from cos_Npi n, sin_pi_div_two]
      ring
    rw [e] at h
    exact h
  have hp := key 1 (by simp)
  have hm := key (-1) (by simp)
  have hst := sp t (Set.left_mem_Icc.2 h1)
  have hc : |cos (N * t) / (2 * N * sin (t / 2))| ≤ 1 / (2 * N * sin (t / 2)) := by
    rw [abs_div, abs_of_pos (show 0 < 2 * N * sin (t / 2) by positivity)]
    gcongr
    exact abs_cos_le_one _
  have hc' := abs_le.1 hc
  have e : 1 / N * (1 / sin (t / 2) - 1 / 2) = 2 * (1 / (2 * N * sin (t / 2))) - 1 / (2 * N) := by
    field_simp
  rw [e, abs_le]
  constructor <;> linarith [hc'.1, hc'.2]

theorem jordan_half {t : ℝ} (h0 : 0 < t) (h1 : t ≤ π) : 1 / sin (t / 2) ≤ π / t := by
  have h := mul_le_sin (x := t / 2) (by linarith) (by linarith)
  have hp := pi_pos
  have h2 : t / π ≤ sin (t / 2) := by
    calc t / π = 2 / π * (t / 2) := by field_simp
      _ ≤ _ := h
  calc 1 / sin (t / 2) ≤ 1 / (t / π) := one_div_le_one_div_of_le (by positivity) h2
    _ = π / t := by field_simp

theorem abs_s_le_aux (n : ℕ) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ π) : |s n t| ≤ B := by
  set N : ℝ := (n : ℝ) + 1 / 2 with hN
  have hNp : 0 < N := by positivity
  rcases le_total (N * t) B with h | h
  · have h2 : |s n t| ≤ ∑ k ∈ range n, t := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [abs_div, abs_of_pos hk, div_le_iff₀ hk]
      calc |sin (((k : ℝ) + 1) * t)| ≤ |((k : ℝ) + 1) * t| := abs_sin_le_abs
        _ = t * ((k : ℝ) + 1) := by rw [abs_of_pos (by positivity)]; ring
    rw [sum_const, card_range, nsmul_eq_mul] at h2
    have : (n : ℝ) * t ≤ N * t := by rw [hN]; nlinarith
    linarith
  · have h2 := s_est n h0 h1
    rw [← hN] at h2
    have h3 := jordan_half h0 h1
    have hp := pi_pos
    have hB : (0 : ℝ) < B := by unfold B; norm_num
    have h4 : 1 / N * (1 / sin (t / 2) - 1 / 2) ≤ π / B := by
      calc 1 / N * (1 / sin (t / 2) - 1 / 2) ≤ 1 / N * (π / t) := by gcongr; linarith
        _ = π / (N * t) := by field_simp
        _ ≤ π / B := by gcongr
    have h5 : |s n t| ≤ |s n t - (π - t) / 2| + (π - t) / 2 := by
      have := abs_add_le (s n t - (π - t) / 2) ((π - t) / 2)
      rwa [sub_add_cancel, abs_of_nonneg (show 0 ≤ (π - t) / 2 by linarith)] at this
    have h6 : π / 2 + π / B ≤ B := by
      have := pi_lt_d4
      unfold B
      norm_num at this ⊢
      linarith
    linarith

theorem abs_s_le (n : ℕ) (t : ℝ) : |s n t| ≤ B := by
  obtain ⟨z, hz, -⟩ := existsUnique_add_zsmul_mem_Ioc Real.two_pi_pos t (-π)
  have e : s n t = s n (t + z • (2 * π)) := by rw [zsmul_eq_mul, s_add_int]
  rw [e]
  set u := t + z • (2 * π)
  have h1 : -π < u := hz.1
  have h2 : u ≤ π := by linarith [hz.2]
  rcases lt_trichotomy u 0 with h | h | h
  · rw [← neg_neg u, s_neg, abs_neg]
    exact abs_s_le_aux n (by linarith) (by linarith)
  · rw [h, s_zero, abs_zero]; unfold B; norm_num
  · exact abs_s_le_aux n h h2

end SineSum
