import GrowDepth.G6
import GrowDepth.G4
/-! Growing depth, part 7: from certified cells to a whole range of angles, all n. -/
open Real Finset
namespace GrowDepth
open SineSum.Nest (P P_pos sin_ge7 sin_le9)
noncomputable def lo (u : ℝ) : ℝ := u - u^3/6 + u^5/120 - u^7/5040
noncomputable def hi (u : ℝ) : ℝ := u - u^3/6 + u^5/120 - u^7/5040 + u^9/362880
theorem le_tan {t u : ℝ} (t0 : 0 ≤ t) (h0 : 0 < u) (h1 : u ≤ 1) (hl : 0 ≤ lo (u/2)) (h : t*(1 - 2*lo (u/2)^2) ≤ lo u) : t ≤ tan u := by
  have hp := pi_gt_three
  have c0 : 0 < cos u := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have a : lo u ≤ sin u := sin_ge7 h0.le
  have b : lo (u/2) ≤ sin (u/2) := sin_ge7 (by linarith)
  have e : cos u = 1 - 2*sin (u/2)^2 := by rw [show u = 2*(u/2) by ring, cos_two_mul, cos_sq']; ring_nf
  have c : lo (u/2)^2 ≤ sin (u/2)^2 := pow_le_pow_left₀ hl b 2
  rw [tan_eq_sin_div_cos, le_div_iff₀ c0]
  have : t*cos u ≤ t*(1 - 2*lo (u/2)^2) := by apply mul_le_mul_of_nonneg_left _ t0; linarith
  linarith
theorem tan_le {t u : ℝ} (t0 : 0 ≤ t) (h0 : 0 < u) (h1 : u ≤ 1) (h : hi u ≤ t*(1 - 2*hi (u/2)^2)) : tan u ≤ t := by
  have hp := pi_gt_three
  have c0 : 0 < cos u := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have a : sin u ≤ hi u := sin_le9 h0.le
  have b : sin (u/2) ≤ hi (u/2) := sin_le9 (by linarith)
  have b0 : 0 ≤ sin (u/2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have e : cos u = 1 - 2*sin (u/2)^2 := by rw [show u = 2*(u/2) by ring, cos_two_mul, cos_sq']; ring_nf
  have c : sin (u/2)^2 ≤ hi (u/2)^2 := pow_le_pow_left₀ b0 b 2
  rw [tan_eq_sin_div_cos, div_le_iff₀ c0]
  have : t*(1 - 2*hi (u/2)^2) ≤ t*cos u := by apply mul_le_mul_of_nonneg_left _ t0; linarith
  linarith
attribute [local irreducible] cells
theorem range {alt : Bool} {q n0 τ N p0 : ℕ} {L : List ℕ} {X0 X1 : ℝ} (hc : cells alt q n0 τ N p0 L = true) (hq : 0 < q) (hL : L ≠ [])
    (x0 : 0 < X0) (x1 : X1 ≤ 2) (hl : 0 ≤ lo (X0/2/2)) (h0 : (p0:ℝ)/q*(1 - 2*lo (X0/2/2)^2) ≤ lo (X0/2))
    (h1 : hi (X1/2) ≤ ((last p0 L : ℕ):ℝ)/q*(1 - 2*hi (X1/2/2)^2)) {x : ℝ} (a : X0 ≤ x) (b : x ≤ X1) :
    (∀ n, 0 < n → n ≤ N → n0 ≤ n → 0 < T alt n x) ∧ (τ:ℝ)/P < T alt N x := by
  have hp := pi_gt_three
  have mono : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v < π/2 → tan u ≤ tan v := fun a b c =>
    (Real.strictMonoOn_tan.monotoneOn) ⟨by linarith, by linarith⟩ ⟨by linarith, c⟩ b
  have hx : 2*arctan (tan (x/2)) = x := by rw [arctan_tan (by linarith) (by linarith)]; ring
  have t0 := (le_tan (by positivity) (by linarith) (by linarith) hl h0).trans (mono (u := X0/2) (v := x/2) (by linarith) (by linarith) (by linarith))
  have t1 := (mono (u := x/2) (v := X1/2) (by linarith) (by linarith) (by linarith)).trans (tan_le (by positivity) (by linarith) (by linarith) h1)
  have := cells_spec hq L p0 hc hL t0 t1
  rwa [hx] at this
theorem left_range {n0 τ N p0 : ℕ} {L : List ℕ} {X0 X1 : ℝ} (hc : cells false 65536 n0 τ N p0 L = true) (hL : L ≠ [])
    (x0 : 0 < X0) (x1 : X1 ≤ 2) (hl : 0 ≤ lo (X0/2/2)) (h0 : (p0:ℝ)/((65536:ℕ):ℝ)*(1 - 2*lo (X0/2/2)^2) ≤ lo (X0/2))
    (h1 : hi (X1/2) ≤ ((last p0 L : ℕ):ℝ)/((65536:ℕ):ℝ)*(1 - 2*hi (X1/2/2)^2))
    (hN : 1 ≤ N) (hf : ((n0:ℝ)-1)*X1 ≤ 3.1415) (hτ : 12*P^2 ≤ τ^2*N) :
    ∀ x, X0 ≤ x → x ≤ X1 → ∀ n, 1 ≤ n → 0 < S n x := by
  intro x a b n hn
  have hp := pi_gt_d4
  have hP := P_pos
  obtain ⟨m1, m2⟩ := range hc (by norm_num) hL x0 x1 hl h0 h1 a b
  simp only [T_false] at m1 m2
  rcases Nat.lt_or_ge n n0 with g | g
  · refine S_first hn (by linarith) (by linarith) ?_
    have : (n:ℝ) + 1 ≤ n0 := by exact_mod_cast g
    nlinarith
  rcases Nat.lt_or_ge N n with g2 | g2
  · have N0 : (0:ℝ) < N := by exact_mod_cast hN
    have t : 2*√3/√N ≤ (τ:ℝ)/P := by
      refine sqle ?_ (by positivity)
      rw [div_pow, div_pow, mul_pow, sq_sqrt (by norm_num), sq_sqrt N0.le, div_le_div_iff₀ N0 (by positivity)]
      have : ((12*P^2 : ℕ):ℝ) ≤ ((τ^2*N : ℕ):ℝ) := by exact_mod_cast hτ
      push_cast at this; linarith
    linarith [S_tail hN g2.le x]
  · exact m1 n hn g2 g
theorem w_le {y Y c m T0 : ℝ} (hy : 0 < y) (hY : y ≤ Y) (_hc : 0 ≤ c) (hm : 0 < m) (hT : 0 ≤ T0) (h : 3*(Y/3.1415)^3*c^2 ≤ T0^2*m) : √3 * √(y/π)^3 * c / √m ≤ T0 := by
  have hp := pi_gt_d4
  refine sqle ?_ hT
  have e : (√(y/π)^3)^2 = (y/π)^3 := by rw [← pow_mul, mul_comm, pow_mul, sq_sqrt (by positivity)]
  rw [div_pow, mul_pow, mul_pow, e, sq_sqrt (by norm_num), sq_sqrt hm.le, div_le_iff₀ hm]
  have Y0 : 0 ≤ Y := hy.le.trans hY
  have : (y/π)^3 ≤ (Y/3.1415)^3 := pow_le_pow_left₀ (by positivity) (div_le_div₀ Y0 hY (by norm_num) hp.le) 3
  nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg c)]
theorem right_A {n0 τ N p0 : ℕ} {L : List ℕ} {X0 X1 : ℝ} (hc : cells true 65536 n0 τ N p0 L = true) (hL : L ≠ [])
    (x0 : 0 < X0) (x1 : X1 ≤ 2) (hl : 0 ≤ lo (X0/2/2)) (h0 : (p0:ℝ)/((65536:ℕ):ℝ)*(1 - 2*lo (X0/2/2)^2) ≤ lo (X0/2))
    (h1 : hi (X1/2) ≤ ((last p0 L : ℕ):ℝ)/((65536:ℕ):ℝ)*(1 - 2*hi (X1/2/2)^2))
    (hN : Even N) (hf : (N:ℝ)*X1 ≤ 3.1415) (hτ : 3*(X1/3.1415)^3*(7/2)^2 ≤ ((τ:ℝ)/P)^2*1) :
    ∀ y, X0 ≤ y → y ≤ X1 → ∀ n, 1 ≤ n → 0 < A n y := by
  intro y a b n hn
  have hp := pi_gt_d4
  have hP := P_pos
  obtain ⟨_, m2⟩ := range hc (by norm_num) hL x0 x1 hl h0 h1 a b
  simp only [T_true] at m2
  have y0 : 0 < y := by linarith
  have w := w_le (m := 1) y0 b (by norm_num) one_pos (by positivity) hτ
  rw [sqrt_one, div_one] at w
  have Ny : (N:ℝ)*y ≤ π := by have : (0:ℝ) ≤ N := Nat.cast_nonneg N
                              nlinarith
  rcases Nat.lt_or_ge n N with g | g
  · refine A_first hn y0 (by linarith) ?_
    have : (n:ℝ) ≤ N := by exact_mod_cast g.le
    nlinarith
  · linarith [A_tail_first hN y0 Ny g]
theorem right_B {n0 τ N p0 : ℕ} (m : ℕ) {L : List ℕ} {X0 X1 : ℝ} (hc : cells true 65536 n0 τ N p0 L = true) (hL : L ≠ [])
    (x0 : 0 < X0) (x1 : X1 ≤ 2) (hl : 0 ≤ lo (X0/2/2)) (h0 : (p0:ℝ)/((65536:ℕ):ℝ)*(1 - 2*lo (X0/2/2)^2) ≤ lo (X0/2))
    (h1 : hi (X1/2) ≤ ((last p0 L : ℕ):ℝ)/((65536:ℕ):ℝ)*(1 - 2*hi (X1/2/2)^2))
    (hf : ((n0:ℝ)-1)*X1 ≤ 3.1415) (hm : 1 ≤ m) (hmy : (m:ℝ)*3.1416 ≤ ((N:ℝ)+1)*X0)
    (hτ : 3*(X1/3.1415)^3*((2*(m:ℝ)+3/2)/m)^2 ≤ ((τ:ℝ)/P)^2*m) :
    ∀ y, X0 ≤ y → y ≤ X1 → ∀ n, 1 ≤ n → 0 < A n y := by
  intro y a b n hn
  have hp := pi_gt_d4
  have hp' := pi_lt_d4
  have hP := P_pos
  obtain ⟨m1, m2⟩ := range hc (by norm_num) hL x0 x1 hl h0 h1 a b
  simp only [T_true] at m1 m2
  have y0 : 0 < y := by linarith
  have M0 : (0:ℝ) < m := by exact_mod_cast hm
  rcases Nat.lt_or_ge n n0 with g | g
  · refine A_first hn y0 (by linarith) ?_
    have : (n:ℝ) + 1 ≤ n0 := by exact_mod_cast g
    nlinarith
  rcases Nat.lt_or_ge N n with g2 | g2
  · have w := w_le (m := m) (c := (2*(m:ℝ)+3/2)/m) y0 b (by positivity) M0 (by positivity) hτ
    have h2 : (m:ℝ)*π ≤ ((N+1:ℕ):ℝ)*y := by
      push_cast
      have : ((N:ℝ)+1)*X0 ≤ ((N:ℝ)+1)*y := by gcongr
      nlinarith
    have := A_tail (N := N) (n := n) (c := (2*(m:ℝ)+3/2)/m) y0 hm h2 (by rw [div_mul_cancel₀ _ M0.ne']) g2.le
    linarith
  · exact m1 n hn g2 g
end GrowDepth
#print axioms GrowDepth.right_B
#print axioms GrowDepth.left_range
