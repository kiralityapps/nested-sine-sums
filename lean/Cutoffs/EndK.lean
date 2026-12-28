import SineSum.Main
/-! Near the ends: |s_n(m x)| is at most a constant times |m|^3 s_n(x). -/
open Real Finset
namespace SineSum.EndK
theorem B0 : (0:ℝ) ≤ B := by unfold B; norm_num
/-- f(0)=0 and f' ≥ 0 give f(y) ≥ 0 -/
theorem grow {f f' : ℝ → ℝ} {y : ℝ} (hy : 0 ≤ y) (hd : ∀ u, 0 ≤ u → u ≤ y → HasDerivAt f (f' u) u) (h0 : f 0 = 0)
    (hp : ∀ u, 0 ≤ u → u ≤ y → 0 ≤ f' u) : 0 ≤ f y := by
  rcases hy.eq_or_lt with rfl | hy
  · exact h0.ge
  obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope f f' hy
    (fun u hu => (hd u hu.1 hu.2).continuousAt.continuousWithinAt) (fun u hu => hd u hu.1.le hu.2.le)
  have := hp c hc.1.le hc.2.le
  rw [e, h0, sub_zero, sub_zero] at this
  by_contra h; push Not at h
  have := div_neg_of_neg_of_pos h hy; linarith
theorem abs_s_lin (n : ℕ) (t : ℝ) : |s n t| ≤ n * |t| := by
  unfold s
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _k ∈ range n, |t| := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hk : (0:ℝ) < (k:ℝ)+1 := by positivity
        rw [abs_div, abs_of_pos hk, div_le_iff₀ hk]
        refine (abs_sin_le_abs).trans (le_of_eq ?_)
        rw [abs_mul, abs_of_pos hk, mul_comm]
    _ = _ := by simp
/-- left end: s_n(x) is at least min(nx/3, 1/2) -/
theorem left_low (n : ℕ) {x : ℝ} (x0 : 0 < x) (x1 : x ≤ 1/20) : n*x/3 ≤ s n x ∨ 1/2 ≤ s n x := by
  rcases le_total (((n:ℝ)+1/2)*x) 2 with h | h
  · left; unfold s
    calc (n:ℝ)*x/3 = ∑ _k ∈ range n, x/3 := by simp; ring
      _ ≤ _ := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' : (k:ℝ)+1 ≤ n := by exact_mod_cast Finset.mem_range.1 hk
        have k0 : (0:ℝ) < (k:ℝ)+1 := by positivity
        rw [le_div_iff₀ k0]
        have u0 : 0 < ((k:ℝ)+1)*x := by positivity
        have u2 : ((k:ℝ)+1)*x ≤ 2 := by nlinarith
        have := Real.sin_gt_sub_cube u0
        set u := ((k:ℝ)+1)*x
        have h3 : u^3/6 ≤ 2*u/3 := by nlinarith [mul_nonneg u0.le (sub_nonneg.2 u2), mul_nonneg (mul_nonneg u0.le u0.le) (sub_nonneg.2 u2)]
        have h4 : x/3*((k:ℝ)+1) = u/3 := by simp only [u]; ring
        rw [h4]
        have h5 : u - u^3/6 ≤ sin u := by
          have := Real.sin_ge_sub_cube u0.le; linarith
        linarith
  · right
    have hp := pi_gt_d2
    have hN : (0:ℝ) < (n:ℝ)+1/2 := by positivity
    have he := s_est n x0 (by linarith)
    have hs : x/2*(999/1000) ≤ sin (x/2) := by
      have := Real.sin_ge_sub_cube (show 0 ≤ x/2 by linarith)
      nlinarith [mul_nonneg x0.le (sub_nonneg.2 x1), mul_nonneg (mul_nonneg x0.le x0.le) (sub_nonneg.2 x1)]
    have hs2 : 1/sin (x/2) ≤ 2003/1000/x := by
      rw [div_le_div_iff₀ (by nlinarith) x0]; nlinarith
    have h3 : 1/((n:ℝ)+1/2) * (1/sin (x/2) - 1/2) ≤ 1/((n:ℝ)+1/2) * (2003/1000/x) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h4 : 1/((n:ℝ)+1/2) * (2003/1000/x) ≤ 2003/2000 := by
      rw [one_div_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have := (abs_le.1 he).1
    linarith
theorem left_K {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (x0 : 0 < x) (x1 : x ≤ 1/20) (m : ℤ) : |s n (m*x)| ≤ 6 * m.natAbs * s n x := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  rcases Nat.eq_zero_or_pos m.natAbs with h | h
  · rw [Int.natAbs_eq_zero.1 h]; simp [s_zero]
  · have h1 : (1:ℝ) ≤ m.natAbs := by exact_mod_cast h
    have h2 : |(m:ℝ)| = m.natAbs := by rw [Nat.cast_natAbs, Int.cast_abs]
    rcases left_low n x0 x1 with h3 | h3
    · have := abs_s_lin n (m*x)
      rw [abs_mul, h2, abs_of_pos x0] at this
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ (m.natAbs:ℝ)) (sub_nonneg.2 h3), mul_nonneg (by linarith : (0:ℝ) ≤ (m.natAbs:ℝ)) (mul_nonneg (by linarith : (0:ℝ) ≤ n) x0.le)]
    · have := abs_s_le n (m*x)
      have hB : B ≤ 3 := by unfold B; norm_num
      nlinarith
/-! right end -/
theorem aD (n : ℕ) {z : ℝ} (hz : 0 < cos (z/2)) :
    HasDerivAt (fun u => s n (π - u)) (1/2*(1 - (-1)^n * cos (((n:ℝ)+1/2)*z) / cos (z/2))) z := by
  have h := (hasDerivAt_s n (π - z)).comp z ((hasDerivAt_id z).const_sub π)
  refine h.congr_deriv ?_
  have d := dirichlet n (π - z)
  have e1 : sin ((π - z)/2) = cos (z/2) := by rw [show (π - z)/2 = π/2 - z/2 by ring, sin_pi_div_two_sub]
  have e2 : sin (((n:ℝ)+1/2)*(π - z)) = (-1)^n * cos (((n:ℝ)+1/2)*z) := by
    rw [mul_sub, Real.sin_sub, sin_Npi, cos_Npi]; ring
  rw [e1, e2] at d
  have d2 : ∑ k ∈ range n, cos (((k:ℝ)+1)*(π - z)) = ((-1)^n * cos (((n:ℝ)+1/2)*z) - cos (z/2)) / (2*cos (z/2)) := by
    rw [eq_div_iff (by positivity)]; linarith
  rw [d2]; generalize cos (((n:ℝ)+1/2)*z) = G
  generalize cos (z/2) = c at hz ⊢
  field_simp; ring
theorem cos_half {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) : 7/8 ≤ cos (z/2) := by
  have := Real.one_sub_sq_div_two_le_cos (x := z/2); nlinarith
theorem a_lin (n : ℕ) {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) : |s n (π - z)| ≤ 11/10*z := by
  have key : ∀ σ : ℝ, |σ| = 1 → 0 ≤ 11/10*z + σ * s n (π - z) := by
    intro σ hσ
    refine grow (f := fun u => 11/10*u + σ * s n (π - u)) (f' := fun u => 11/10 + σ*(1/2*(1 - (-1)^n * cos (((n:ℝ)+1/2)*u) / cos (u/2)))) h0 ?_ ?_ ?_
    · intro u u0 u1
      have c := cos_half u0 (u1.trans h1)
      have := ((hasDerivAt_id u).const_mul (11/10:ℝ)).add ((aD n (by linarith : 0 < cos (u/2))).const_mul σ)
      exact this.congr_deriv (by simp)
    · simp [s_pi]
    · intro u u0 u1
      have c := cos_half u0 (u1.trans h1)
      have c0 : 0 < cos (u/2) := by linarith
      have b : |(-1:ℝ)^n * cos (((n:ℝ)+1/2)*u) / cos (u/2)| ≤ 8/7 := by
        rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos c0, div_le_iff₀ c0]
        have := abs_cos_le_one (((n:ℝ)+1/2)*u); linarith
      have b2 : |σ*(1/2*(1 - (-1)^n * cos (((n:ℝ)+1/2)*u) / cos (u/2)))| ≤ 11/10 := by
        rw [abs_mul, hσ, one_mul, abs_le]; have := abs_le.1 b; constructor <;> linarith
      have := (abs_le.1 b2).1; linarith
  have a := key 1 (by simp); have b := key (-1) (by simp)
  rw [abs_le]; constructor <;> linarith
theorem even_form {n : ℕ} (hn : Even n) {u : ℝ} (c0 : 0 < cos (u/2)) :
    1/2*(1 - (-1)^n * cos (((n:ℝ)+1/2)*u) / cos (u/2)) = sin (((n:ℝ)+1)*u/2) * sin (n*u/2) / cos (u/2) := by
  have h := Real.cos_sub_cos (u/2) (((n:ℝ)+1/2)*u)
  rw [show (u/2 + ((n:ℝ)+1/2)*u)/2 = ((n:ℝ)+1)*u/2 by ring, show (u/2 - ((n:ℝ)+1/2)*u)/2 = -(n*u/2) by ring, sin_neg] at h
  rw [hn.neg_one_pow, one_mul]
  generalize cos (((n:ℝ)+1/2)*u) = G at h ⊢
  generalize cos (u/2) = c at h c0 ⊢
  have h' : sin (((n:ℝ)+1)*u/2) * sin (n*u/2) = (c - G)/2 := by linarith
  rw [h']; field_simp
theorem a_cub {n : ℕ} (hn : Even n) {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) : |s n (π - z)| ≤ 1/10*(n*((n:ℝ)+1))*z^3 := by
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have key : ∀ σ : ℝ, |σ| = 1 → 0 ≤ 1/10*(n*((n:ℝ)+1))*z^3 + σ * s n (π - z) := by
    intro σ hσ
    refine grow (f := fun u => 1/10*(n*((n:ℝ)+1))*u^3 + σ * s n (π - u))
      (f' := fun u => 1/10*(n*((n:ℝ)+1))*(3*u^2) + σ*(1/2*(1 - (-1)^n * cos (((n:ℝ)+1/2)*u) / cos (u/2)))) h0 ?_ ?_ ?_
    · intro u u0 u1
      have c := cos_half u0 (u1.trans h1)
      have := ((hasDerivAt_pow 3 u).const_mul (1/10*(n*((n:ℝ)+1)))).add ((aD n (by linarith : 0 < cos (u/2))).const_mul σ)
      exact this.congr_deriv (by norm_num)
    · simp [s_pi]
    · intro u u0 u1
      have c := cos_half u0 (u1.trans h1)
      have c0 : 0 < cos (u/2) := by linarith
      show 0 ≤ 1/10*(n*((n:ℝ)+1))*(3*u^2) + σ*(1/2*(1 - (-1)^n * cos (((n:ℝ)+1/2)*u) / cos (u/2)))
      rw [even_form hn c0]
      have b1 : |sin (((n:ℝ)+1)*u/2)| ≤ ((n:ℝ)+1)*u/2 := (abs_sin_le_abs).trans (le_of_eq (abs_of_nonneg (by positivity)))
      have b2 : |sin ((n:ℝ)*u/2)| ≤ (n:ℝ)*u/2 := (abs_sin_le_abs).trans (le_of_eq (abs_of_nonneg (by positivity)))
      have b : |σ*(sin (((n:ℝ)+1)*u/2) * sin (n*u/2) / cos (u/2))| ≤ 1/10*(n*((n:ℝ)+1))*(3*u^2) := by
        rw [abs_mul, hσ, one_mul, abs_div, abs_mul, abs_of_pos c0, div_le_iff₀ c0]
        have b3 := mul_le_mul b1 b2 (abs_nonneg _) (by positivity)
        have b4 : 0 ≤ (n*((n:ℝ)+1))*u^2 := by positivity
        nlinarith
      have := (abs_le.1 b).1; linarith
  have a := key 1 (by simp); have b := key (-1) (by simp)
  rw [abs_le]; constructor <;> linarith
theorem right_low {n : ℕ} {y : ℝ} (y0 : 0 < y) (y1 : y ≤ 1/20) :
    16/100*y ≤ s n (π - y) ∨ (Even n ∧ 3/100*(n*((n:ℝ)+1))*y^3 ≤ s n (π - y)) := by
  have hp := pi_gt_d2
  have hN : (0:ℝ) < (n:ℝ)+1/2 := by positivity
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  rcases le_total (3/2) (((n:ℝ)+1/2)*y) with h | h
  · left
    have he := s_est n (show 0 < π - y by linarith) (by linarith)
    rw [show (π - y)/2 = π/2 - y/2 by ring, sin_pi_div_two_sub] at he
    have c : 999/1000 ≤ cos (y/2) := by have := Real.one_sub_sq_div_two_le_cos (x := y/2); nlinarith
    have c2 : 1/cos (y/2) ≤ 1002/1000 := by rw [div_le_iff₀ (by linarith)]; linarith
    have h3 : 1/((n:ℝ)+1/2) ≤ 2/3*y := by rw [div_le_iff₀ hN]; nlinarith
    have h4 : 1/((n:ℝ)+1/2) * (1/cos (y/2) - 1/2) ≤ 2/3*y*(502/1000) :=
      mul_le_mul h3 (by linarith) (by have : 1 ≤ 1/cos (y/2) := by rw [le_div_iff₀ (by linarith)]; linarith [cos_le_one (y/2)]
                                      linarith) (by positivity)
    have := (abs_le.1 he).1
    linarith
  · rcases Nat.even_or_odd n with hn | hn
    · right; refine ⟨hn, ?_⟩
      have := grow (f := fun u => s n (π - u) - 3/100*(n*((n:ℝ)+1))*u^3)
        (f' := fun u => (1/2*(1 - (-1)^n * cos (((n:ℝ)+1/2)*u) / cos (u/2))) - 3/100*(n*((n:ℝ)+1))*(3*u^2)) y0.le ?_ ?_ ?_
      · linarith
      · intro u u0 u1
        have c := cos_half u0 (by linarith)
        have := (aD n (by linarith : 0 < cos (u/2))).sub ((hasDerivAt_pow 3 u).const_mul (3/100*(n*((n:ℝ)+1))))
        exact this.congr_deriv (by norm_num)
      · simp [s_pi]
      · intro u u0 u1
        have c := cos_half u0 (by linarith)
        have c0 : 0 < cos (u/2) := by linarith
        show 0 ≤ (1/2*(1 - (-1)^n * cos (((n:ℝ)+1/2)*u) / cos (u/2))) - 3/100*(n*((n:ℝ)+1))*(3*u^2)
        rw [even_form hn c0]
        have hu : ((n:ℝ)+1/2)*u ≤ 3/2 := le_trans (mul_le_mul_of_nonneg_left u1 hN.le) h
        have j : ∀ v : ℝ, 0 ≤ v → v ≤ π/2 → 3/5*v ≤ sin v := by
          intro v v0 v1
          refine le_trans ?_ (Real.mul_le_sin v0 v1)
          have : (3/5:ℝ) ≤ 2/π := by rw [le_div_iff₀ pi_pos]; linarith [pi_lt_d2]
          exact mul_le_mul_of_nonneg_right this v0
        have b1 := j (((n:ℝ)+1)*u/2) (by positivity) (by nlinarith)
        have b2 := j ((n:ℝ)*u/2) (by positivity) (by nlinarith)
        have b3 := mul_le_mul b1 b2 (by positivity) (le_trans (by positivity) b1)
        have b5 : sin (((n:ℝ)+1)*u/2) * sin (n*u/2) ≤ sin (((n:ℝ)+1)*u/2) * sin (n*u/2) / cos (u/2) := by
          rw [le_div_iff₀ c0]; exact mul_le_of_le_one_right (le_trans (by positivity) b3) (cos_le_one _)
        nlinarith
    · left
      have := grow (f := fun u => s n (π - u) - 1/2*u)
        (f' := fun u => (1/2*(1 - (-1)^n * cos (((n:ℝ)+1/2)*u) / cos (u/2))) - 1/2) y0.le ?_ ?_ ?_
      · linarith
      · intro u u0 u1
        have c := cos_half u0 (by linarith)
        have := (aD n (by linarith : 0 < cos (u/2))).sub ((hasDerivAt_id u).const_mul (1/2:ℝ))
        exact this.congr_deriv (by simp)
      · simp [s_pi]
      · intro u u0 u1
        have c := cos_half u0 (by linarith)
        have c0 : 0 < cos (u/2) := by linarith
        have hu : ((n:ℝ)+1/2)*u ≤ 3/2 := le_trans (mul_le_mul_of_nonneg_left u1 hN.le) h
        have : 0 ≤ cos (((n:ℝ)+1/2)*u) := cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith) (by linarith)
        rw [hn.neg_one_pow]
        have : 0 ≤ cos (((n:ℝ)+1/2)*u) / cos (u/2) := by positivity
        linarith [show -1 * cos (((n:ℝ)+1/2)*u) / cos (u/2) = -(cos (((n:ℝ)+1/2)*u) / cos (u/2)) by ring]
theorem s_odd_shift (n : ℕ) {p : ℕ} (hp : Odd p) (y : ℝ) : s n (p*(π - y)) = s n (π - p*y) := by
  obtain ⟨j, rfl⟩ := hp
  rw [← s_add_int n (π - ((2*j+1:ℕ):ℝ)*y) j]; congr 1; push_cast; ring
theorem right_K {n : ℕ} (hn : 2 ≤ n) {y : ℝ} (y0 : 0 < y) (y1 : y ≤ 1/20) {m : ℤ} (hm : Odd m) :
    |s n (m*(π - y))| ≤ 18 * (m.natAbs:ℝ)^3 * s n (π - y) := by
  have hp : Odd m.natAbs := Int.natAbs_odd.2 hm
  have h1 : |s n (m*(π - y))| = |s n (π - m.natAbs*y)| := by
    rw [← s_odd_shift n hp]
    have h2 : ((m.natAbs:ℕ):ℝ) = |(m:ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [h2]
    rcases abs_choice (m:ℝ) with h | h
    · rw [h]
    · rw [h, neg_mul, s_neg, abs_neg]
  rw [h1]; generalize m.natAbs = p at hp ⊢
  have p1 : (1:ℝ) ≤ p := by exact_mod_cast hp.pos
  have n2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have p3 : (p:ℝ) ≤ (p:ℝ)^3 := le_self_pow₀ p1 (by norm_num)
  have y3 : 0 < y^3 := by positivity
  have hy3 : y^3 ≤ y := pow_le_of_le_one y0.le (by linarith) (by norm_num)
  have p30 : (0:ℝ) < (p:ℝ)^3 := by positivity
  have low : 16/100*y^3 ≤ s n (π - y) := by
    rcases right_low (n := n) y0 y1 with h | ⟨_, h⟩
    · linarith
    · have : 6*y^3 ≤ (n*((n:ℝ)+1))*y^3 := mul_le_mul_of_nonneg_right (by nlinarith) y3.le
      nlinarith
  have hA := mul_le_mul_of_nonneg_left low p30.le
  rcases le_total 1 (p*y) with h | h
  · have hB := abs_s_le n (π - p*y)
    have hB' : B ≤ 288/100 := by unfold B; norm_num
    have h3 : 1 ≤ (p*y)^3 := one_le_pow₀ h
    rw [mul_pow] at h3
    linarith
  · have z0 : 0 ≤ p*y := by positivity
    rcases right_low (n := n) y0 y1 with h2 | ⟨he, h2⟩
    · have := a_lin n z0 h
      have h4 := mul_le_mul_of_nonneg_left h2 p30.le
      have h5 := mul_le_mul_of_nonneg_right p3 y0.le
      have h6 : 0 ≤ (p:ℝ)^3*y := by positivity
      linarith
    · have h3 := a_cub he z0 h
      rw [mul_pow] at h3
      have h4 := mul_le_mul_of_nonneg_left h2 p30.le
      have h5 : 0 ≤ (n*((n:ℝ)+1))*((p:ℝ)^3*y^3) := by positivity
      linarith
end SineSum.EndK
#print axioms SineSum.EndK.left_K
#print axioms SineSum.EndK.right_K
