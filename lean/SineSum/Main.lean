import SineSum.Expansion
import SineSum.CheckA
import SineSum.CheckM
import SineSum.Large
/-! # Part 5: Alzer's conjecture with the best constant -/
open Real Finset Filter
open scoped Nat
noncomputable section
namespace SineSum

theorem L_pos {x : ℝ} (x0 : 0 < x) (x1 : x < π) : 0 < L x := by
  have h := sin_pos_of_pos_of_lt_pi x0 x1
  have h2 : -1 < cos x := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi x0.le le_rfl x1
    rwa [cos_pi] at this
  unfold L; exact mul_pos h (by linarith)

/-- `s_n ≥ (3/5) L` for every `n ≥ 2`. -/
theorem s_ge {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (x0 : 0 < x) (x1 : x < π) : 3 / 5 * L x ≤ s n x := by
  rcases le_or_gt n 20 with h | h
  · have hs := sin_pos_of_pos_of_lt_pi x0 x1
    have c1 : -1 < cos x := by
      have := Real.cos_lt_cos_of_nonneg_of_le_pi x0.le le_rfl x1
      rwa [cos_pi] at this
    have c2 : cos x < 1 := by
      have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl x1.le x0
      rwa [cos_zero] at this
    have hp := chkO_sound 8 (A_checks n (Finset.mem_Icc.2 ⟨hn, h⟩)) (by norm_num) (c := cos x)
      (by push_cast; linarith) (by push_cast; linarith)
    have e := Pn_ev h x
    have h2 := mul_pos hs hp
    rw [An, ev_add, ev_smul] at h2
    simp only [ev] at h2
    push_cast at h2
    have hD : (0 : ℝ) < D20 := by unfold D20; norm_num
    have h3 : 0 < (D20 : ℝ) * (5 * s n x - 3 * L x) := by
      unfold L; linear_combination h2 + 5 * e
    have := (mul_pos_iff_of_pos_left hD).1 h3
    linarith
  · exact s_ge_large (by omega) x0 x1

theorem s_pos {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (x0 : 0 < x) (x1 : x < π) : 0 < s n x :=
  lt_of_lt_of_le (by have := L_pos x0 x1; positivity) (s_ge hn x0 x1)

theorem q_succ (m : ℕ) : q (m + 1) = q m / (2 * (m + 1)) := by
  unfold q; rw [Nat.factorial_succ, pow_succ]; push_cast; field_simp
theorem q_pos (m : ℕ) : 0 < q m := by unfold q; positivity
theorem q_tail (m : ℕ) : q (m + 5) ≤ 1 / 3840 * (1 / 12) ^ m := by
  induction m with
  | zero => norm_num [q, Nat.factorial]
  | succ m ih =>
    rw [show m + 1 + 5 = (m + 5) + 1 by ring, q_succ, pow_succ]
    have h : (12 : ℝ) ≤ 2 * (((m + 5 : ℕ) : ℝ) + 1) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
    calc q (m + 5) / (2 * (((m + 5 : ℕ) : ℝ) + 1)) ≤ q (m + 5) / 12 := by gcongr; exact (q_pos _).le
      _ ≤ _ := by linarith
theorem q3_tail (m : ℕ) : ((m : ℝ) + 5) ^ 3 * q (m + 5) ≤ 125 / 3840 * (1 / 4) ^ m := by
  induction m with
  | zero => norm_num [q, Nat.factorial]
  | succ m ih =>
    rw [show m + 1 + 5 = (m + 5) + 1 by ring, q_succ, pow_succ (1 / 4 : ℝ) m]
    have hm := Nat.cast_nonneg (α := ℝ) m
    have hq := q_pos (m + 5)
    have h : (((m + 1 : ℕ) : ℝ) + 5) ^ 3 * (q (m + 5) / (2 * (((m + 5 : ℕ) : ℝ) + 1))) =
        ((m : ℝ) + 6) ^ 2 / 2 * q (m + 5) := by push_cast; field_simp; ring
    rw [h]
    have h2 : ((m : ℝ) + 6) ^ 2 / 2 ≤ ((m : ℝ) + 5) ^ 3 * (1 / 4) := by
      nlinarith [pow_nonneg hm 3, pow_nonneg hm 2]
    calc ((m : ℝ) + 6) ^ 2 / 2 * q (m + 5) ≤ ((m : ℝ) + 5) ^ 3 * (1 / 4) * q (m + 5) := by gcongr
      _ ≤ _ := by linarith

/-- Keep `m = 1, 3` and bound the rest by a geometric series. -/
theorem S_ge (n : ℕ) (x C r : ℝ) (r0 : 0 ≤ r) (r1 : r < 1)
    (h : ∀ m : ℕ, -(C * r ^ m) ≤ (1 - (-1) ^ (m + 5)) * J (m + 5) * s n ((m + 5 : ℕ) * x)) :
    2 * J 1 * s n x + 2 * J 3 * s n (3 * x) - C / (1 - r) ≤ S n x := by
  have h1 := (hasSum_nat_add_iff' 5).2 (S_hasSum n x)
  have h2 := ((hasSum_geometric_of_lt_one r0 r1).mul_left C).neg
  have h3 := hasSum_le h h2 h1
  norm_num [sum_range_succ] at h3
  rw [div_eq_mul_inv]
  linarith

theorem coef_nonneg (m : ℕ) : 0 ≤ (1 - (-1 : ℝ) ^ m) ∧ (1 - (-1 : ℝ) ^ m) ≤ 2 := by
  rcases neg_one_pow_eq_or ℝ m with h | h <;> rw [h] <;> norm_num

/-- The outer range: `x` within `π/3` of `0` or `π`. -/
theorem outer {n : ℕ} (hn : 2 ≤ n) {x δ : ℝ} (d0 : 0 < δ) (d1 : δ < π / 3) (hx : x = δ ∨ x = π - δ) :
    1 / 2 * L x < S n x := by
  have hp := pi_gt_d2
  have hp4 := pi_lt_d2
  have x0 : 0 < x := by rcases hx with rfl | rfl <;> linarith
  have x1 : x < π := by rcases hx with rfl | rfl <;> linarith
  have hBp : (0 : ℝ) < B := by unfold B; norm_num
  -- odd multiples
  have hodd : ∀ i : ℕ, (((2 * i + 1 : ℕ) : ℝ) * δ < π) → 0 < s n ((2 * i + 1 : ℕ) * x) := by
    intro i hi
    have hi0 : 0 < ((2 * i + 1 : ℕ) : ℝ) * δ := by positivity
    rcases hx with rfl | rfl
    · exact s_pos hn hi0 hi
    · have e : ((2 * i + 1 : ℕ) : ℝ) * (π - δ) = (π - ((2 * i + 1 : ℕ) : ℝ) * δ) + ((i : ℤ) : ℝ) * (2 * π) := by
        push_cast; ring
      rw [e, s_add_int]
      exact s_pos hn (by linarith) (by linarith)
  have hS := S_ge n x (2 * B * (δ / π) ^ 3 * (125 / 3840)) (1 / 4) (by norm_num) (by norm_num) (by
    intro m
    have hr : 0 ≤ 2 * B * (δ / π) ^ 3 * (125 / 3840) * (1 / 4) ^ m := by positivity
    rcases Nat.even_or_odd (m + 5) with he | ho
    · rw [he.neg_one_pow]; simp only [sub_self, zero_mul]; linarith
    · rw [ho.neg_one_pow]
      obtain ⟨i, hi⟩ := ho
      have hJ := J_nonneg (m + 5)
      rcases lt_or_ge (((m + 5 : ℕ) : ℝ) * δ) π with h | h
      · have := hodd i (by rw [← hi]; exact h)
        rw [← hi] at this
        have : 0 ≤ (1 - (-1 : ℝ)) * J (m + 5) * s n ((m + 5 : ℕ) * x) := by positivity
        linarith
      · have h1 : 1 ≤ (((m + 5 : ℕ) : ℝ) * (δ / π)) ^ 3 := by
          apply one_le_pow₀
          rw [← mul_div_assoc, le_div_iff₀ pi_pos]; linarith
        have h2 := (abs_le.1 (abs_s_le n ((m + 5 : ℕ) * x))).1
        have h3 := J_le_q (m + 5)
        have h4 := q3_tail m
        have h5 : J (m + 5) ≤ (δ / π) ^ 3 * (125 / 3840 * (1 / 4) ^ m) := by
          calc J (m + 5) ≤ q (m + 5) * 1 := by linarith
            _ ≤ q (m + 5) * (((m + 5 : ℕ) : ℝ) * (δ / π)) ^ 3 := by gcongr; exact (q_pos _).le
            _ = (δ / π) ^ 3 * (((m : ℝ) + 5) ^ 3 * q (m + 5)) := by push_cast; ring
            _ ≤ _ := by gcongr
        have h6 : J (m + 5) * -B ≤ J (m + 5) * s n ((m + 5 : ℕ) * x) := mul_le_mul_of_nonneg_left h2 hJ
        have h7 := mul_le_mul_of_nonneg_right h5 hBp.le
        linarith)
  have h3 : 0 < s n (3 * x) := by
    have := hodd 1 (by push_cast; linarith)
    norm_num at this
    exact this
  have h1 := s_ge hn x0 x1
  have hL := L_pos x0 x1
  -- lower bound for L
  have hLd : 37 / 100 * δ ^ 3 ≤ L x := by
    have hs := sin_ge_sub_cube d0.le
    have hc := cos_le_one_sub_sq_div_two_add_pow_four δ
    have hc0 : 0 ≤ cos δ := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
    have hd2 : δ ^ 2 ≤ 1.1025 := by nlinarith
    have hs0 : 0 ≤ sin δ := sin_nonneg_of_nonneg_of_le_pi d0.le (by linarith)
    have e1 : 0.816 * δ ≤ sin δ := by nlinarith
    have e2 : 0.454 * δ ^ 2 ≤ 1 - cos δ := by nlinarith [sq_nonneg δ]
    have e3 : 37 / 100 * δ ^ 3 ≤ sin δ * (1 - cos δ) := by
      calc 37 / 100 * δ ^ 3 ≤ (0.816 * δ) * (0.454 * δ ^ 2) := by nlinarith [pow_pos d0 3]
        _ ≤ _ := by gcongr
    rcases hx with rfl | rfl
    · unfold L; nlinarith
    · rwa [L_pi_sub]
  have hpi3 : (30.9 : ℝ) ≤ π ^ 3 := by
    calc (30.9 : ℝ) ≤ 3.14 ^ 3 := by norm_num
      _ ≤ π ^ 3 := by gcongr
  have ht : 2 * B * (δ / π) ^ 3 * (125 / 3840) / (1 - 1 / 4) ≤ 0.0077 * δ ^ 3 := by
    rw [div_pow]
    have hz : δ ^ 3 / π ^ 3 ≤ δ ^ 3 / 30.9 := by gcongr
    have hd3 := pow_pos d0 3
    unfold B
    generalize δ ^ 3 / π ^ 3 = z at hz ⊢
    generalize δ ^ 3 = w at hz hd3 ⊢
    norm_num at hz ⊢
    linarith
  have h5 : 88 / 100 * s n x ≤ 2 * J 1 * s n x := by
    have := s_pos hn x0 x1
    have := J1_ge
    gcongr; linarith
  have h6 : 0 ≤ 2 * J 3 * s n (3 * x) := by have := J_nonneg 3; positivity
  have := pow_pos d0 3
  linarith

/-- The middle range. -/
theorem middle {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (h1 : π / 3 ≤ x) (h2 : x ≤ 2 * π / 3) : 1 / 2 * L x < S n x := by
  have hp := pi_pos
  have x0 : 0 < x := by linarith
  have x1 : x < π := by linarith
  have hBp : (0 : ℝ) < B := by unfold B; norm_num
  have hS := S_ge n x (2 * B / 3840) (1 / 12) (by norm_num) (by norm_num) (by
    intro m
    have hc := coef_nonneg (m + 5)
    have hJ := J_nonneg (m + 5)
    have hq := (J_le_q (m + 5)).trans (q_tail m)
    have hs := abs_s_le n ((m + 5 : ℕ) * x)
    have h : |(1 - (-1 : ℝ) ^ (m + 5)) * J (m + 5) * s n ((m + 5 : ℕ) * x)| ≤ 2 * (1 / 3840 * (1 / 12) ^ m) * B := by
      rw [abs_mul, abs_mul, abs_of_nonneg hc.1, abs_of_nonneg hJ]
      gcongr
      exact hc.2
    have := (abs_le.1 h).1
    linarith)
  have hs := s_pos hn x0 x1
  have h5 : 88 / 100 * s n x ≤ 2 * J 1 * s n x := by
    have := J1_ge
    gcongr; linarith
  have h3 := abs_le.1 (abs_s_le n (3 * x))
  have j1 := J3_ge
  have j2 := J3_le
  have h6 : 391 / 10000 * s n (3 * x) - 28 / 1000000 * B ≤ 2 * J 3 * s n (3 * x) := by
    nlinarith [h3.1, h3.2]
  rcases le_or_gt n 20 with h | h
  · have c1 : cos x ≤ 1 / 2 := by
      rw [← Real.cos_pi_div_three]; exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) x1.le h1
    have c2 : -(1 / 2) ≤ cos x := by
      have := Real.cos_le_cos_of_nonneg_of_le_pi x0.le (by linarith) h2
      rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three] at this
      exact this
    have hsx := sin_pos_of_pos_of_lt_pi x0 x1
    have hsx2 : 0.866 ≤ sin x := by
      have := Real.sin_sq_add_cos_sq x
      have : cos x ^ 2 ≤ 1 / 4 := by nlinarith
      nlinarith
    have hpos := mul_pos hsx (chk_sound 8 (M_checks n (Finset.mem_Icc.2 ⟨hn, h⟩)) (by norm_num) (c := cos x)
      (by push_cast; linarith) (by push_cast; linarith))
    have e := Pn_ev h x
    have e3 := Pn_ev h (3 * x)
    have a1 : ev [0, -3, 0, 4] (cos x) = cos (3 * x) := by
      rw [Real.cos_three_mul]; simp only [ev]; push_cast; ring
    have a2 : sin x * ev [-1, 0, 4] (cos x) = sin (3 * x) := by
      rw [Real.sin_three_mul]; simp only [ev]; push_cast
      linear_combination 4 * sin x * Real.sin_sq_add_cos_sq x
    rw [Mn, ev_add, ev_add, ev_smul, ev_smul, ev_mul, ev_comp, a1] at hpos
    rw [← a2] at e3
    simp only [ev] at hpos e3
    push_cast at hpos e3
    have hD : (0 : ℝ) < D20 := by unfold D20; norm_num
    have h7 : 0 < (D20 : ℝ) * (8800 * s n x + 391 * s n (3 * x) - 19 * sin x - 5000 * L x) := by
      unfold L; linear_combination hpos + 8800 * e + 391 * e3
    have h8 := (mul_pos_iff_of_pos_left hD).1 h7
    unfold B at hS h6
    linarith
  · have h7 := mid_large (by omega : 21 ≤ n) h1 h2
    have h8 : -(28 / 1000000 * B) - 391 / 10000 * B ≤ 2 * J 3 * s n (3 * x) := by linarith [h3.1]
    unfold B at hS h8
    linarith

theorem one_case {x : ℝ} (x0 : 0 < x) (x1 : x < π) : 1 / 2 * L x < S 1 x := by
  have hs := sin_pos_of_pos_of_lt_pi x0 x1
  have h := sin_gt_sub_cube hs
  have hc : cos x < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl x1.le x0
    rwa [cos_zero] at this
  have hc' := neg_one_le_cos x
  have h2 := Real.sin_sq_add_cos_sq x
  have e : S 1 x = sin (sin x) := by simp [S]
  rw [e, L]
  have h3 : sin x ^ 3 = sin x * ((1 - cos x) * (1 + cos x)) := by
    linear_combination sin x * h2
  rw [h3] at h
  have h4 : 0 < sin x * ((1 - cos x) * (2 - cos x)) := by
    have : 0 < 1 - cos x := by linarith
    have : 0 < 2 - cos x := by linarith
    positivity
  nlinarith

theorem main {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (x0 : 0 < x) (x1 : x < π) : 1 / 2 * L x < S n x := by
  rcases eq_or_lt_of_le hn with rfl | h
  · exact one_case x0 x1
  · rcases lt_or_ge x (π / 3) with h1 | h1
    · exact outer h x0 h1 (Or.inl rfl)
    · rcases le_or_gt x (2 * π / 3) with h2 | h2
      · exact middle h h1 h2
      · exact outer h (δ := π - x) (by linarith) (by linarith) (Or.inr (by ring))

theorem S_eq (n : ℕ) (x : ℝ) : S n x = ∑ k ∈ Finset.Icc 1 n, sin (sin (k * x)) / k := by
  rw [S, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  refine sum_congr (by simp) fun k _ => ?_
  push_cast; rw [add_comm (1 : ℝ)]

/-- **Theorem 2 of the paper.** For all `n ≥ 1` and `0 < x < π`,
`∑_{k=1}^n sin(sin kx)/k > (1/2) sin x (1 + cos x)`. -/
theorem sine_sum_lower_bound (n : ℕ) (hn : 1 ≤ n) (x : ℝ) (x0 : 0 < x) (x1 : x < π) :
    1 / 2 * (sin x * (1 + cos x)) < ∑ k ∈ Finset.Icc 1 n, sin (sin (k * x)) / k := by
  rw [← S_eq]; exact main hn x0 x1

/-- **Alzer's conjecture.** -/
theorem alzer (n : ℕ) (hn : 1 ≤ n) (x : ℝ) (x0 : 0 < x) (x1 : x < π) :
    0 < ∑ k ∈ Finset.Icc 1 n, sin (sin (k * x)) / k := by
  have h := sine_sum_lower_bound n hn x x0 x1
  have := L_pos x0 x1
  unfold L at this
  linarith

/-- **The constant 1/2 is best possible**: any larger constant already fails for `n = 1`. -/
theorem half_is_best (c : ℝ) (hc : 1 / 2 < c) :
    ∃ x, 0 < x ∧ x < π ∧ ∑ k ∈ Finset.Icc (1 : ℕ) 1, sin (sin ((k : ℝ) * x)) / (k : ℝ) < c * (sin x * (1 + cos x)) := by
  have hc0 : 0 < c := by linarith
  have he : 0 < 2 - 1 / c := by
    have : 1 / c < 2 := by rw [div_lt_iff₀ hc0]; linarith
    linarith
  refine ⟨min 1 (2 - 1 / c), lt_min one_pos he, lt_of_le_of_lt (min_le_left _ _) (by linarith [pi_gt_three]), ?_⟩
  set x := min 1 (2 - 1 / c) with hx
  have x0 : 0 < x := lt_min one_pos he
  have x1 : x ≤ 1 := min_le_left _ _
  have x2 : x ≤ 2 - 1 / c := min_le_right _ _
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi x0 (by linarith [pi_gt_three])
  have h1 : 1 - x ^ 2 / 2 ≤ cos x := one_sub_sq_div_two_le_cos
  have h2 : 1 / c < 1 + cos x := by nlinarith
  have h3 : 1 < c * (1 + cos x) := by rw [div_lt_iff₀ hc0] at h2; linarith
  simp only [Finset.Icc_self, sum_singleton, Nat.cast_one, one_mul, div_one]
  calc sin (sin x) < sin x := sin_lt hs
    _ < sin x * (c * (1 + cos x)) := by nlinarith
    _ = _ := by ring

end SineSum
