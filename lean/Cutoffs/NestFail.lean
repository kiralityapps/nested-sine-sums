import Mathlib
/-! For every r ≥ 37 the sum `∑_{k ≤ n} sin(sin(⋯sin(k x)⋯))/k` with r nested sines takes a negative value.
One point (r = 37, n = 420, x = 839π/1260) is checked in exact integer arithmetic; an induction gives all r ≥ 37. -/
open Real Finset
namespace SineSum.Nest

/-! ### Integer bounds for sine, in units of 1/P -/
def P : ℕ := 1099511627776
def upS (X : ℕ) : ℕ :=
  min P ((X * (362880 * P^8 + 3024 * X^4 * P^4 + X^8) - X * (60480 * X^2 * P^6 + 72 * X^6 * P^2)) / (362880 * P^8) + 1)
def loS (X : ℕ) : ℕ :=
  (X * (5040 * P^6 + 42 * X^4 * P^2) - X * (840 * X^2 * P^4 + X^6)) / (5040 * P^6)
def itU : ℕ → ℕ → ℕ
  | 0, X => X
  | r + 1, X => upS (itU r X)
def itL : ℕ → ℕ → ℕ
  | 0, X => X
  | r + 1, X => loS (itL r X)
def A : ℕ := 314159265358979323846
def Q : ℕ := 126000000000000000000000
def up0 (m : ℕ) : ℕ :=
  ((6227020800 * (m*A) * Q^12 + 51891840 * (m*A)^5 * Q^8 + 17160 * (m*A)^9 * Q^4 + (m*A)^13
    - (1037836800 * (m*A)^3 * Q^10 + 1235520 * (m*A)^7 * Q^6 + 156 * (m*A)^11 * Q^2)) * P) / (6227020800 * Q^13) + 2
def lo0 (m : ℕ) : ℕ :=
  ((39916800 * (m*A) * Q^10 + 332640 * (m*A)^5 * Q^6 + 110 * (m*A)^9 * Q^2
    - (6652800 * (m*A)^3 * Q^8 + 7920 * (m*A)^7 * Q^4 + (m*A)^11)) * P) / (39916800 * Q^11) - 1
def totU (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => totU r j + (itU r (up0 (min (421 + 3*j) (839 - 3*j))) / (3*j+1) + 1)
def totL (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => totL r j + (itL r (lo0 (418 - 3*j)) / (3*j+2) + itL r (lo0 (3*j+3)) / (3*j+3))

theorem P_pos : (0:ℝ) < P := by norm_num [P]

theorem sin_le9 {y : ℝ} (hy : 0 ≤ y) : sin y ≤ y - y^3/6 + y^5/120 - y^7/5040 + y^9/362880 := by
  rcases hy.eq_or_lt with rfl | hy
  · simp
  have h := Real.sin_lt_sum_of_pos hy (n := 5) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
theorem sin_ge7 {y : ℝ} (hy : 0 ≤ y) : y - y^3/6 + y^5/120 - y^7/5040 ≤ sin y := by
  rcases hy.eq_or_lt with rfl | hy
  · simp
  have h := Real.sum_lt_sin_of_pos hy (n := 4) (by decide) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
theorem sin_le13 {y : ℝ} (hy : 0 ≤ y) : sin y ≤ y - y^3/6 + y^5/120 - y^7/5040 + y^9/362880 - y^11/39916800 + y^13/6227020800 := by
  rcases hy.eq_or_lt with rfl | hy
  · simp
  have h := Real.sin_lt_sum_of_pos hy (n := 7) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
theorem sin_ge11 {y : ℝ} (hy : 0 ≤ y) : y - y^3/6 + y^5/120 - y^7/5040 + y^9/362880 - y^11/39916800 ≤ sin y := by
  rcases hy.eq_or_lt with rfl | hy
  · simp
  have h := Real.sum_lt_sin_of_pos hy (n := 6) (by decide) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith

/-- truncated subtraction and floor division, upper form -/
theorem up_div (a b d : ℕ) (hd : 0 < d) : ((a:ℝ) - b) / d ≤ (((a - b) / d + 1 : ℕ) : ℝ) := by
  have h1 : ((a:ℝ) - b) ≤ ((a - b : ℕ) : ℝ) := by
    have : (a:ℝ) ≤ ((a - b : ℕ) : ℝ) + b := by
      have h : a ≤ a - b + b := by omega
      exact_mod_cast h
    linarith
  have h2 : ((a - b : ℕ) : ℝ) < d * (((a - b) / d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_mul_div_succ (a - b) hd
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  rw [div_le_iff₀ hd']; linarith
/-- lower form: either the floor is below the quotient or it is zero -/
theorem lo_div (a b d : ℕ) (_hd : 0 < d) {s : ℝ} (hs : 0 ≤ s) (h : ((a:ℝ) - b) / d ≤ s) : (((a - b) / d : ℕ) : ℝ) ≤ s := by
  rcases le_total a b with hab | hab
  · simpa [Nat.sub_eq_zero_of_le hab] using hs
  · have h1 : (((a - b) / d : ℕ) : ℝ) ≤ ((a - b : ℕ) : ℝ) / d := Nat.cast_div_le
    rw [Nat.cast_sub hab] at h1; exact h1.trans h

theorem upS_spec {x : ℝ} {X : ℕ} (h0 : 0 ≤ x) (h : x ≤ X / P) (hX : X ≤ P) : sin x ≤ (upS X : ℝ) / P := by
  have hP := P_pos
  have hX1 : (X:ℝ) / P ≤ 1 := by rw [div_le_one hP]; exact_mod_cast hX
  have hm : sin x ≤ sin ((X:ℝ) / P) := by
    apply sin_le_sin_of_le_of_le_pi_div_two <;> linarith [pi_gt_three]
  have h9 := sin_le9 (y := (X:ℝ) / P) (by positivity)
  have hu := up_div (X * (362880 * P^8 + 3024 * X^4 * P^4 + X^8)) (X * (60480 * X^2 * P^6 + 72 * X^6 * P^2)) (362880 * P^8) (by norm_num [P])
  rw [le_div_iff₀ hP]
  unfold upS; rw [Nat.cast_min]
  refine le_min (by nlinarith [sin_le_one x]) (le_trans ?_ hu)
  have : sin x * P ≤ ((X:ℝ)/P - (X/P)^3/6 + (X/P)^5/120 - (X/P)^7/5040 + (X/P)^9/362880) * P :=
    mul_le_mul_of_nonneg_right (hm.trans h9) hP.le
  refine this.trans (le_of_eq ?_)
  push_cast; field_simp; ring

theorem loS_spec {x : ℝ} {X : ℕ} (h : (X:ℝ) / P ≤ x) (h1 : x ≤ 1) : (loS X : ℝ) / P ≤ sin x := by
  have hP := P_pos
  have h0 : 0 ≤ (X:ℝ) / P := by positivity
  have hm : sin ((X:ℝ) / P) ≤ sin x := by
    apply sin_le_sin_of_le_of_le_pi_div_two <;> linarith [pi_gt_three]
  have h7 := sin_ge7 h0
  have hs : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_gt_three])
  rw [div_le_iff₀ hP]
  refine lo_div _ _ _ (by norm_num [P]) (by positivity) ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (h7.trans hm) hP.le)
  push_cast; field_simp; ring

theorem up0_spec (m : ℕ) (hm : m ≤ 630) : sin (m * (π / 1260)) ≤ (up0 m : ℝ) / P := by
  have hP := P_pos
  have hQ : (0:ℝ) < Q := by norm_num [Q]
  set y : ℝ := ((m * A : ℕ) : ℝ) / Q with hy
  have h0 : 0 ≤ y := by positivity
  have hm' : (m:ℝ) ≤ 630 := by exact_mod_cast hm
  have hm0 : (0:ℝ) ≤ m := by positivity
  have hd : |m * (π / 1260) - y| ≤ 1 / P := by
    have e : m * (π / 1260) - y = m * ((π - 3.14159265358979323846) / 1260) := by
      rw [hy]; norm_num [A, Q]; ring
    have a1 := pi_gt_d20; have a2 := pi_lt_d20
    rw [e, abs_of_nonneg (by apply mul_nonneg hm0; linarith)]
    have : m * ((π - 3.14159265358979323846) / 1260) ≤ 630 * ((3.14159265358979323847 - 3.14159265358979323846) / 1260) := by
      apply mul_le_mul hm' (by linarith) (by linarith) (by norm_num)
    refine this.trans (by norm_num [P])
  have hl := (abs_le.1 ((abs_sin_sub_sin_le (m * (π / 1260)) y).trans hd)).2
  have h13 := sin_le13 h0
  have hu := up_div ((6227020800 * (m*A) * Q^12 + 51891840 * (m*A)^5 * Q^8 + 17160 * (m*A)^9 * Q^4 + (m*A)^13) * P)
    ((1037836800 * (m*A)^3 * Q^10 + 1235520 * (m*A)^7 * Q^6 + 156 * (m*A)^11 * Q^2) * P) (6227020800 * Q^13) (by norm_num [Q])
  rw [← Nat.sub_mul] at hu
  have hc : (up0 m : ℝ) = (((6227020800 * (m*A) * Q^12 + 51891840 * (m*A)^5 * Q^8 + 17160 * (m*A)^9 * Q^4 + (m*A)^13
    - (1037836800 * (m*A)^3 * Q^10 + 1235520 * (m*A)^7 * Q^6 + 156 * (m*A)^11 * Q^2)) * P / (6227020800 * Q^13) + 1 : ℕ) : ℝ) + 1 := by
    unfold up0; push_cast; ring
  rw [le_div_iff₀ hP, hc]
  have e2 : (y - y^3/6 + y^5/120 - y^7/5040 + y^9/362880 - y^11/39916800 + y^13/6227020800) * P ≤ _ := (le_of_eq (by
    rw [hy]; push_cast; field_simp; ring)).trans hu
  have : sin (m * (π / 1260)) * P ≤ (y - y^3/6 + y^5/120 - y^7/5040 + y^9/362880 - y^11/39916800 + y^13/6227020800 + 1 / P) * P :=
    mul_le_mul_of_nonneg_right (by linarith) hP.le
  have e3 : (1 / (P:ℝ)) * P = 1 := by field_simp
  rw [add_mul, e3] at this
  linarith

theorem lo0_spec (m : ℕ) (hm : m ≤ 630) : (lo0 m : ℝ) / P ≤ sin (m * (π / 1260)) := by
  have hP := P_pos
  have hQ : (0:ℝ) < Q := by norm_num [Q]
  set y : ℝ := ((m * A : ℕ) : ℝ) / Q with hy
  have h0 : 0 ≤ y := by positivity
  have hm' : (m:ℝ) ≤ 630 := by exact_mod_cast hm
  have hm0 : (0:ℝ) ≤ m := by positivity
  have hyle : y ≤ m * (π / 1260) := by
    have e : m * (π / 1260) - y = m * ((π - 3.14159265358979323846) / 1260) := by
      rw [hy]; norm_num [A, Q]; ring
    have : 0 ≤ m * ((π - 3.14159265358979323846) / 1260) := by
      apply mul_nonneg hm0; linarith [pi_gt_d20]
    linarith
  have hhalf : m * (π / 1260) ≤ π / 2 := by nlinarith [pi_pos]
  have hmono : sin y ≤ sin (m * (π / 1260)) := by
    apply sin_le_sin_of_le_of_le_pi_div_two <;> linarith [pi_pos]
  have hs : 0 ≤ sin (m * (π / 1260)) := sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
  have h11 := sin_ge11 h0
  rw [div_le_iff₀ hP]
  have hl := lo_div ((39916800 * (m*A) * Q^10 + 332640 * (m*A)^5 * Q^6 + 110 * (m*A)^9 * Q^2) * P)
    ((6652800 * (m*A)^3 * Q^8 + 7920 * (m*A)^7 * Q^4 + (m*A)^11) * P) (39916800 * Q^11) (by norm_num [Q])
    (s := sin (m * (π / 1260)) * P) (by positivity) (by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (h11.trans hmono) hP.le)
      rw [hy]; push_cast; field_simp; ring)
  rw [← Nat.sub_mul] at hl
  refine le_trans ?_ hl
  unfold lo0; exact_mod_cast Nat.sub_le _ _

/-! ### Iterated sine -/
theorem it_mem (r : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ sin^[r] x ∧ sin^[r] x ≤ 1 := by
  induction r with
  | zero => exact ⟨h0, h1⟩
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨sin_nonneg_of_nonneg_of_le_pi ih.1 (by linarith [ih.2, pi_gt_three]), sin_le_one _⟩
theorem it_pos (r : ℕ) {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) : 0 < sin^[r] x := by
  induction r with
  | zero => exact h0
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact sin_pos_of_pos_of_lt_pi ih (by linarith [(it_mem r h0.le h1).2, pi_gt_three])
theorem it_mono (r : ℕ) {x y : ℝ} (h0 : 0 ≤ x) (h : x ≤ y) (h1 : y ≤ 1) : sin^[r] x ≤ sin^[r] y := by
  induction r with
  | zero => exact h
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have a := it_mem r h0 (h.trans h1); have b := it_mem r (h0.trans h) h1
    apply sin_le_sin_of_le_of_le_pi_div_two <;> linarith [pi_gt_three, a.1, b.2]
theorem it_neg (r : ℕ) (x : ℝ) : sin^[r] (-x) = -sin^[r] x := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, sin_neg]
theorem itU_le (r X : ℕ) (hX : X ≤ P) : itU r X ≤ P := by
  cases r with
  | zero => exact hX
  | succ r => exact min_le_left _ _
theorem itU_spec (r : ℕ) {x : ℝ} {X : ℕ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (h : x ≤ X / P) (hX : X ≤ P) : sin^[r] x ≤ (itU r X : ℝ) / P := by
  induction r with
  | zero => exact h
  | succ r ih => rw [Function.iterate_succ_apply']; exact upS_spec (it_mem r h0 h1).1 ih (itU_le r X hX)
theorem itL_spec (r : ℕ) {x : ℝ} {X : ℕ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (h : (X:ℝ) / P ≤ x) : (itL r X : ℝ) / P ≤ sin^[r] x := by
  induction r with
  | zero => exact h
  | succ r ih => rw [Function.iterate_succ_apply']; exact loS_spec ih (it_mem r h0 h1).2

/-! ### The three residue classes at x = 839π/1260 -/
noncomputable def p1 (j : ℕ) : ℝ := sin ((421 + 3*j : ℝ) * (π / 1260))
noncomputable def p2 (j : ℕ) : ℝ := sin ((418 - 3*j : ℝ) * (π / 1260))
noncomputable def p3 (j : ℕ) : ℝ := sin ((3*j + 3 : ℝ) * (π / 1260))
noncomputable def W (r h : ℕ) : ℝ :=
  ∑ j ∈ range h, (sin^[r] (p1 j) / (3*j+1) - sin^[r] (p2 j) / (3*j+2) - sin^[r] (p3 j) / (3*j+3))

theorem sum_three (g : ℕ → ℝ) (h : ℕ) : ∑ k ∈ range (3*h), g k = ∑ j ∈ range h, (g (3*j) + g (3*j+1) + g (3*j+2)) := by
  induction h with
  | zero => simp
  | succ h ih => rw [show 3*(h+1) = 3*h+1+1+1 by ring, sum_range_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ]; ring

theorem sum_eq_W (r h : ℕ) :
    ∑ k ∈ range (3*h), sin^[r] (sin (((k:ℝ)+1) * (839*π/1260))) / ((k:ℝ)+1) = W r h := by
  rw [sum_three]; unfold W
  refine sum_congr rfl fun j _ => ?_
  have a1 : sin ((((3*j:ℕ):ℝ)+1) * (839*π/1260)) = p1 j := by
    unfold p1
    rw [show (((3*j:ℕ):ℝ)+1) * (839*π/1260) = (π - (421 + 3*j) * (π/1260)) + j * (2*π) by push_cast; ring, sin_add_nat_mul_two_pi, sin_pi_sub]
  have a2 : sin ((((3*j+1:ℕ):ℝ)+1) * (839*π/1260)) = -p2 j := by
    unfold p2
    rw [show (((3*j+1:ℕ):ℝ)+1) * (839*π/1260) = ((418 - 3*j) * (π/1260) + π) + j * (2*π) by push_cast; ring, sin_add_nat_mul_two_pi, sin_add_pi]
  have a3 : sin ((((3*j+2:ℕ):ℝ)+1) * (839*π/1260)) = -p3 j := by
    unfold p3
    rw [show (((3*j+2:ℕ):ℝ)+1) * (839*π/1260) = -((3*j + 3) * (π/1260)) + ((j+1:ℕ):ℝ) * (2*π) by push_cast; ring, sin_add_nat_mul_two_pi, sin_neg]
  rw [a1, a2, a3, it_neg, it_neg]; push_cast; ring

theorem p_bounds {j : ℕ} (hj : j < 140) :
    (0 ≤ p1 j ∧ p1 j ≤ 1 ∧ sin (π/3) ≤ p1 j) ∧ (0 ≤ p2 j ∧ p2 j ≤ 1 ∧ p2 j ≤ sin (π/3)) ∧ (0 ≤ p3 j ∧ p3 j ≤ 1 ∧ p3 j ≤ sin (π/3)) := by
  have hj' : (j:ℝ) ≤ 139 := by exact_mod_cast Nat.lt_succ_iff.1 hj
  have hj0 : (0:ℝ) ≤ j := by positivity
  have hp := pi_pos
  have c0 : 0 ≤ sin (π/3) := by rw [sin_pi_div_three]; positivity
  have b1 : sin (π/3) ≤ p1 j := by
    unfold p1
    rcases le_total ((421 + 3*j : ℝ) * (π / 1260)) (π/2) with h | h
    · apply sin_le_sin_of_le_of_le_pi_div_two _ h <;> nlinarith
    · rw [← sin_pi_sub (((421 + 3*j : ℝ)) * (π / 1260))]
      apply sin_le_sin_of_le_of_le_pi_div_two <;> nlinarith
  refine ⟨⟨c0.trans b1, sin_le_one _, b1⟩, ⟨?_, sin_le_one _, ?_⟩, ⟨?_, sin_le_one _, ?_⟩⟩
  · exact sin_nonneg_of_nonneg_of_le_pi (by apply mul_nonneg <;> [linarith; positivity]) (by nlinarith)
  · unfold p2; apply sin_le_sin_of_le_of_le_pi_div_two <;> nlinarith
  · exact sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
  · unfold p3; apply sin_le_sin_of_le_of_le_pi_div_two <;> nlinarith

/-! ### One more sine only makes it worse -/
theorem ratio {D C : ℝ} (hD : 0 < D) (hDC : D ≤ C) (hC : C ≤ 1) : sin C * D ≤ C * sin D := by
  have hC0 : 0 < C := hD.trans_le hDC
  have hx : C ∈ Set.Icc 0 π := ⟨hC0.le, by linarith [pi_gt_three]⟩
  have hy : (0:ℝ) ∈ Set.Icc 0 π := ⟨le_rfl, pi_pos.le⟩
  have ha : 0 ≤ D / C := by positivity
  have hb : 0 ≤ 1 - D / C := by rw [sub_nonneg, div_le_one hC0]; exact hDC
  have h := strictConcaveOn_sin_Icc.concaveOn.2 hx hy ha hb (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, sin_zero, div_mul_cancel₀ _ hC0.ne'] at h
  have h2 : D / C * sin C * C = D * sin C := by field_simp
  nlinarith [mul_le_mul_of_nonneg_right h hC0.le]

theorem W_step (r n : ℕ) (hn140 : n ≤ 140) (h : W r n < 0) : W (r+1) n < 0 := by
  set c := sin (π/3) with hc
  have c0 : 0 < c := by rw [hc, sin_pi_div_three]; positivity
  have c1 : c ≤ 1 := sin_le_one _
  have D0 : 0 < sin^[r] c := it_pos r c0 c1
  have D1 : 0 < sin^[r+1] c := it_pos (r+1) c0 c1
  have key : W (r+1) n * sin^[r] c ≤ W r n * sin^[r+1] c := by
    unfold W; rw [sum_mul, sum_mul]
    refine sum_le_sum fun j hj => ?_
    obtain ⟨⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩, ⟨d0, d1, d2⟩⟩ := p_bounds ((mem_range.1 hj).trans_le hn140)
    have t1 : sin^[r+1] (p1 j) * sin^[r] c ≤ sin^[r] (p1 j) * sin^[r+1] c := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ratio D0 (it_mono r c0.le a2 a1) (it_mem r a0 a1).2
    have low : ∀ p : ℝ, 0 ≤ p → p ≤ c → sin^[r] p * sin^[r+1] c ≤ sin^[r+1] p * sin^[r] c := by
      intro p hp0 hpc
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rcases (it_mem r hp0 (hpc.trans c1)).1.eq_or_lt with h0 | h0
      · rw [← h0]; simp
      · have := ratio h0 (it_mono r hp0 hpc c1) (it_mem r c0.le c1).2; linarith
    have t2 := low _ b0 b2
    have t3 := low _ d0 d2
    have q1 := div_le_div_of_nonneg_right t1 (show (0:ℝ) ≤ 3*j+1 by positivity)
    have q2 := div_le_div_of_nonneg_right t2 (show (0:ℝ) ≤ 3*j+2 by positivity)
    have q3 := div_le_div_of_nonneg_right t3 (show (0:ℝ) ≤ 3*j+3 by positivity)
    simp only [sub_mul, div_mul_eq_mul_div]; linarith
  by_contra hn
  have := mul_nonneg (not_lt.1 hn) D0.le
  have := mul_neg_of_neg_of_pos h D1
  linarith

/-! ### The integer check -/
theorem start_ok : ∀ j ∈ range 140, up0 (min (421 + 3*j) (839 - 3*j)) ≤ P := by decide +kernel
theorem check : totU 36 140 < totL 36 140 := by decide +kernel
attribute [irreducible] totU totL itU itL up0 lo0 P W

theorem W_le (r h : ℕ) (hh : h ≤ 140) : W r h ≤ ((totU r h : ℝ) - totL r h) / P := by
  have hP := P_pos
  induction h with
  | zero => simp [W, totU, totL]
  | succ h ih =>
    have hlt : h < 140 := hh
    have ih := ih (by omega)
    obtain ⟨⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩, ⟨d0, d1, d2⟩⟩ := p_bounds hlt
    have e1 : p1 h = sin (((min (421 + 3*h) (839 - 3*h) : ℕ) : ℝ) * (π / 1260)) := by
      unfold p1
      rcases le_total (421 + 3*h) (839 - 3*h) with g | g
      · rw [min_eq_left g]; push_cast; rfl
      · rw [min_eq_right g, ← sin_pi_sub, Nat.cast_sub (by omega)]; congr 1; push_cast; ring
    have e2 : p2 h = sin (((418 - 3*h : ℕ) : ℝ) * (π / 1260)) := by
      unfold p2; rw [Nat.cast_sub (by omega)]; push_cast; rfl
    have e3 : p3 h = sin (((3*h + 3 : ℕ) : ℝ) * (π / 1260)) := by unfold p3; push_cast; rfl
    have s1 := itU_spec r a0 a1 (e1 ▸ up0_spec _ (by omega)) (start_ok h (mem_range.2 hlt))
    have s2 := itL_spec r b0 b1 (e2 ▸ lo0_spec _ (by omega))
    have s3 := itL_spec r d0 d1 (e3 ▸ lo0_spec _ (by omega))
    have u1 : sin^[r] (p1 h) / (3*h+1) ≤ ((itU r (up0 (min (421 + 3*h) (839 - 3*h))) / (3*h+1) + 1 : ℕ) : ℝ) / P := by
      have := up_div (itU r (up0 (min (421 + 3*h) (839 - 3*h)))) 0 (3*h+1) (by omega)
      simp only [Nat.cast_zero, sub_zero, Nat.sub_zero] at this
      calc _ ≤ ((itU r (up0 (min (421 + 3*h) (839 - 3*h))) : ℝ) / P) / (3*h+1) := div_le_div_of_nonneg_right s1 (by positivity)
        _ = ((itU r (up0 (min (421 + 3*h) (839 - 3*h))) : ℝ) / ((3*h+1 : ℕ):ℝ)) / P := by push_cast; ring
        _ ≤ _ := div_le_div_of_nonneg_right this hP.le
    have lw : ∀ (X d : ℕ) (v : ℝ), 0 < d → (X:ℝ) / P ≤ v → ((X / d : ℕ) : ℝ) / P ≤ v / d := by
      intro X d v hd hv
      calc _ ≤ ((X:ℝ) / d) / P := div_le_div_of_nonneg_right Nat.cast_div_le hP.le
        _ = ((X:ℝ) / P) / d := by ring
        _ ≤ _ := div_le_div_of_nonneg_right hv (by positivity)
    have l2 := lw _ (3*h+2) _ (by omega) s2
    have l3 := lw _ (3*h+3) _ (by omega) s3
    have hW : W r (h+1) = W r h + (sin^[r] (p1 h) / (3*h+1) - sin^[r] (p2 h) / (3*h+2) - sin^[r] (p3 h) / (3*h+3)) := by
      unfold W; rw [sum_range_succ]
    rw [hW, totU, totL, Nat.cast_add, Nat.cast_add (totL r h), Nat.cast_add (itL r _ / _)]
    rw [show ((3*h+2 : ℕ):ℝ) = 3*h+2 by push_cast; ring] at l2
    rw [show ((3*h+3 : ℕ):ℝ) = 3*h+3 by push_cast; ring] at l3
    simp only [sub_div, add_div] at ih ⊢
    linarith

theorem W_base : W 36 140 < 0 := by
  have h := W_le 36 140 le_rfl
  have hc : (totU 36 140 : ℝ) < totL 36 140 := Nat.cast_lt.2 check
  have hn : ((totU 36 140 : ℝ) - totL 36 140) / P < 0 := div_neg_of_neg_of_pos (sub_neg.2 hc) P_pos
  exact lt_of_le_of_lt h hn
theorem W_neg (r : ℕ) (hr : 36 ≤ r) : W r 140 < 0 := by
  induction r, hr using Nat.le_induction with
  | base => exact W_base
  | succ r _ ih => exact W_step r 140 le_rfl ih

/-- **Every depth of 37 or more nested sines fails**, already at n = 420 and x = 839π/1260. -/
theorem nested_sine_fails (r : ℕ) (hr : 37 ≤ r) :
    ∃ x : ℝ, 0 < x ∧ x < π ∧ ∑ k ∈ Finset.Icc (1:ℕ) 420, sin^[r] ((k:ℝ) * x) / (k:ℝ) < 0 := by
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  refine ⟨839*π/1260, by positivity, by nlinarith [pi_pos], ?_⟩
  have h := W_neg q (by omega)
  have g := sum_eq_W q 140
  have e : ∀ n : ℕ, ∑ k ∈ Finset.Icc (1:ℕ) n, sin^[q + 1] ((k:ℝ) * (839*π/1260)) / (k:ℝ)
      = ∑ k ∈ range n, sin^[q] (sin (((k:ℝ)+1) * (839*π/1260))) / ((k:ℝ)+1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, sum_range_succ, Function.iterate_succ_apply]; push_cast; rfl
  rw [e 420]
  rw [show 3 * 140 = 420 by norm_num] at g
  rw [g]; exact h
end SineSum.Nest
#check @SineSum.Nest.nested_sine_fails
#print axioms SineSum.Nest.nested_sine_fails
