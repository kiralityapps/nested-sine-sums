import Mathlib
/-! Growing depth, part 1: facts about the k-fold sine on [0,π]. -/
open Real Finset
namespace GrowDepth
/-- the k-fold sine -/
noncomputable def f (k : ℕ) (z : ℝ) : ℝ := sin^[k] z
@[simp] theorem f_zero (z : ℝ) : f 0 z = z := rfl
theorem f_succ (k : ℕ) (z : ℝ) : f (k+1) z = sin (f k z) := Function.iterate_succ_apply' _ _ _
theorem f_one (z : ℝ) : f 1 z = sin z := rfl
theorem f_neg (k : ℕ) (z : ℝ) : f k (-z) = -f k z := by
  induction k with
  | zero => rfl
  | succ k ih => rw [f_succ, f_succ, ih, sin_neg]
theorem f_abs_le_one {k : ℕ} (hk : 1 ≤ k) (z : ℝ) : |f k z| ≤ 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
  rw [f_succ]; exact abs_sin_le_one _
theorem f_nonneg {k : ℕ} {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ π) : 0 ≤ f k z := by
  induction k with
  | zero => exact h0
  | succ k ih =>
    rw [f_succ]; refine sin_nonneg_of_nonneg_of_le_pi ih ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact h1
    · linarith [(abs_le.1 (f_abs_le_one hk z)).2, pi_gt_three]
theorem f_le_half {k : ℕ} {z : ℝ} (h1 : z ≤ π/2) : f k z ≤ π/2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact h1
  · linarith [(abs_le.1 (f_abs_le_one hk z)).2, pi_gt_three]
theorem f_succ_le {k : ℕ} {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ π) : f (k+1) z ≤ f k z := by
  rw [f_succ]; exact sin_le (f_nonneg h0 h1)
theorem f_mono {k : ℕ} {u v : ℝ} (h0 : 0 ≤ u) (h : u ≤ v) (h1 : v ≤ π/2) : f k u ≤ f k v := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [f_succ, f_succ]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [f_nonneg (k := k) h0 (by linarith : u ≤ π), pi_pos]) (f_le_half h1) ih
theorem f_anti {k : ℕ} (hk : 1 ≤ k) {u v : ℝ} (h0 : π/2 ≤ u) (h : u ≤ v) (h1 : v ≤ π) : f k v ≤ f k u := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [f_one, f_one, ← sin_pi_sub v, ← sin_pi_sub u]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith)
  | succ k hk ih =>
    rw [f_succ, f_succ]
    have := (abs_le.1 (f_abs_le_one hk u)).2
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [f_nonneg (k := k) (by linarith [pi_pos] : 0 ≤ v) h1, pi_pos])
      (by linarith [pi_gt_three]) ih
/-- deeper nesting rises more slowly -/
theorem f_rise {p k : ℕ} (hpk : p ≤ k) {u v : ℝ} (h0 : 0 ≤ u) (h : u ≤ v) (h1 : v ≤ π/2) : f k v - f k u ≤ f p v - f p u := by
  induction k, hpk using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    rw [f_succ, f_succ]
    have hm := f_mono (k := k) h0 h h1
    have := (abs_le.1 (Real.abs_sin_sub_sin_le (f k v) (f k u))).2
    rw [abs_of_nonneg (by linarith)] at this; linarith
/-- sin²v·(1+v²/3) ≤ v² on [0,1] -/
theorem sin_up {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) : sin v^2 * (1 + v^2/3) ≤ v^2 := by
  have a := sin_le_sub_cube_add_pow_five h0
  have b := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_gt_three])
  have t0 : 0 ≤ v^2 := sq_nonneg v
  have t1 : v^2 ≤ 1 := by nlinarith
  have c : sin v^2 ≤ (v - v^3/6 + v^5/120)^2 := pow_le_pow_left₀ b a 2
  have d : (v - v^3/6 + v^5/120)^2 * (1 + v^2/3) ≤ v^2 := by
    have e : v^2 - (v - v^3/6 + v^5/120)^2 * (1 + v^2/3) =
        v^2 * ((v^2)^2 * (1/15 - (13/1080)*v^2 + (37/43200)*(v^2)^2 - (v^2)^3/43200)) := by ring
    have g : 0 ≤ 1/15 - (13/1080)*v^2 + (37/43200)*(v^2)^2 - (v^2)^3/43200 := by
      have : (v^2)^3 ≤ 1 := pow_le_one₀ t0 t1
      nlinarith [sq_nonneg (v^2)]
    have : 0 ≤ v^2 * ((v^2)^2 * (1/15 - (13/1080)*v^2 + (37/43200)*(v^2)^2 - (v^2)^3/43200)) := by positivity
    linarith
  exact (mul_le_mul_of_nonneg_right c (by positivity)).trans d
/-- **Deep nesting is small**: |f_k| ≤ √(3/(k+2)). -/
theorem f_sq_le {k : ℕ} (hk : 1 ≤ k) (z : ℝ) : f k z^2 * (k+2) ≤ 3 := by
  induction k, hk using Nat.le_induction with
  | base => rw [f_one]; push_cast; nlinarith [sin_sq_le_one z]
  | succ k hk ih =>
    have h1 := f_abs_le_one hk z
    have a := sin_up (abs_nonneg (f k z)) h1
    rw [sq_abs] at a
    have e : sin |f k z|^2 = f (k+1) z^2 := by
      rw [f_succ]; rcases abs_choice (f k z) with h | h <;> rw [h]
      rw [sin_neg]; ring
    rw [e] at a
    set u := f k z^2 with hu
    have hu0 : 0 ≤ u := sq_nonneg _
    have hw : 0 ≤ f (k+1) z^2 := sq_nonneg _
    push_cast
    have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    -- w(1+u/3) ≤ u, u(k+2) ≤ 3
    have : f (k+1) z^2 * (k+1+2) * (1+u/3) ≤ 3 * (1+u/3) := by nlinarith
    exact le_of_mul_le_mul_right this (by positivity)
theorem f_abs_le {k : ℕ} (hk : 1 ≤ k) (z : ℝ) : |f k z| ≤ √3 / √k := by
  have h := f_sq_le hk z
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  rw [le_div_iff₀ (sqrt_pos.2 hk')]
  refine abs_le_of_sq_le_sq' ?_ (sqrt_nonneg 3) |>.2
  rw [mul_pow, sq_abs, sq_sqrt hk'.le, sq_sqrt (by norm_num)]
  nlinarith [sq_nonneg (f k z)]
/-- f_k(z)/z falls on (0,π] -/
theorem f_ratio {k : ℕ} {u v : ℝ} (h0 : 0 < u) (h : u ≤ v) (h1 : v ≤ π) : f k v * u ≤ f k u * v := by
  induction k with
  | zero => simp [mul_comm]
  | succ k ih =>
    rw [f_succ, f_succ]
    have a0 := f_nonneg (k := k) h0.le (h.trans h1)
    have b0 := f_nonneg (k := k) (h0.le.trans h) h1
    have av : f k v ≤ π := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact h1
      · linarith [(abs_le.1 (f_abs_le_one hk v)).2, pi_gt_three]
    have au : f k u ≤ π := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact h.trans h1
      · linarith [(abs_le.1 (f_abs_le_one hk u)).2, pi_gt_three]
    have s0 := sin_nonneg_of_nonneg_of_le_pi a0 au
    have hv : 0 < v := h0.trans_le h
    rcases le_total (f k v) (f k u) with c | c
    · -- values fall: use that sin is … on [0,π] only through the two cases of k
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp only [f_zero] at c ⊢; have : u = v := le_antisymm h c
        rw [this]
      · have : sin (f k v) ≤ sin (f k u) := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
          (by linarith [(abs_le.1 (f_abs_le_one hk u)).2, pi_gt_three]) c
        nlinarith
    · -- concavity of sin: sin b / b ≤ sin a / a
      rcases a0.eq_or_lt with ha | ha
      · rw [← ha] at ih ⊢
        have : f k v = 0 := by nlinarith
        rw [this]; simp
      have hc : sin (f k v) * f k u ≤ sin (f k u) * f k v := by
        have hq : f k u / f k v ≤ 1 := (div_le_one (ha.trans_le c)).2 c
        have := strictConcaveOn_sin_Icc.concaveOn.2 (⟨le_rfl, pi_pos.le⟩ : (0:ℝ) ∈ Set.Icc 0 π) (⟨b0, av⟩ : f k v ∈ Set.Icc 0 π)
          (sub_nonneg.2 hq) (div_nonneg a0 b0) (sub_add_cancel _ _)
        simp only [smul_eq_mul, mul_zero, sin_zero, zero_add] at this
        rw [div_mul_cancel₀ _ (ha.trans_le c).ne', div_mul_eq_mul_div, div_le_iff₀ (ha.trans_le c)] at this; linarith
      -- sin b · u · a ≤ sin a · b · u ≤ sin a · a · v
      have : (sin (f k v) * u) * f k u ≤ (sin (f k u) * v) * f k u := by
        calc _ = (sin (f k v) * f k u) * u := by ring
          _ ≤ (sin (f k u) * f k v) * u := by gcongr
          _ = sin (f k u) * (f k v * u) := by ring
          _ ≤ sin (f k u) * (f k u * v) := by gcongr
          _ = _ := by ring
      exact le_of_mul_le_mul_right this ha
end GrowDepth
#print axioms GrowDepth.f_ratio
#print axioms GrowDepth.f_abs_le
#print axioms GrowDepth.f_rise
