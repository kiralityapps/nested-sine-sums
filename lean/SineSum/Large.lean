import SineSum.Cert
/-! # Part 4: `s_n ≥ (3/5) L` for `n ≥ 21`, and the middle range -/
open Real Finset
noncomputable section
namespace SineSum
def C10 (y : ℝ) : ℝ := 1 - y^2/2 + y^4/24 - y^6/720 + y^8/40320 - y^10/3628800
def S9 (y : ℝ) : ℝ := y - y^3/6 + y^5/120 - y^7/5040 + y^9/362880
def Ech : List ℤ := [3715891200, 0, -464486400, 0, 9676800, 0, -80640, 0, 360, 0, -1]
def Efar : List ℤ := [-8155259876671488000000, 175338087348436992000000, -1019407484583936000000, -127120113327616819200000, 21237655928832000000, 39907679255868211200000, -176980466073600000, -6195431289512263680000, 790091366400000, 547404927068160000000, -2194698240000, -31304304619628544000, 0, 1254024896366592000, 0, -36748443800678400, 0, 800746626355200, 0, -12945413779200, 0, 152371497600, 0, -1239390720, 0, 6600672, 0, -22446, 0, 43]
def Emid : List ℤ := [-270718744762036047052800, 925785101199747317760000, 23074900058048141721600, -641737399695279390720000, -480727084542669619200, 199666246968032624640000, 4006059037855580160, -30978221869967081472000, -17884192133283840, 2737029391690825728000, 49678311481344, -156521536310226124800, 0, 6270124481832960000, 0, -183742219003392000, 0, 4003733131776000, 0, -64727068896000, 0, 761857488000, 0, -6196953600, 0, 33003360, 0, -112230, 0, 215]
theorem Ech_ev (y : ℝ) : ev Ech y = 3715891200 * C10 (y / 2) := by
  simp only [Ech, ev, C10]; push_cast; ring
theorem Efar_ev (y : ℝ) : ev Efar y = 350676174696873984000000 *
    ((1 * (y / 2 + 1 / 43) - 0 - 3 / 5 * (S9 y * (1 - C10 y))) * C10 (y / 2) - 1 * (2 / 43)) := by
  simp only [Efar, ev, C10, S9]; push_cast; ring
theorem Emid_ev (y : ℝ) : ev Emid y = 2104057048181243904000000 *
    ((88 / 100 * (y / 2 + 1 / 43) - 1082 / 10000 - 1 / 2 * (S9 y * (1 - C10 y))) * C10 (y / 2) - 88 / 100 * (2 / 43)) := by
  simp only [Emid, ev, C10, S9]; push_cast; ring
theorem Ech_ok : chk 8 0 3 1 Ech = true := by decide +kernel
theorem Efar_ok : chk 8 30 285 100 Efar = true := by decide +kernel
theorem Emid_ok : chk 8 104 210 100 Emid = true := by decide +kernel

theorem C10_le (y : ℝ) : C10 y ≤ cos y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [C10]
  · have h := Real.sum_lt_cos hy (n := 6) (by decide) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    unfold C10; linarith
theorem le_S9 {y : ℝ} (hy : 0 < y) : sin y ≤ S9 y := by
  have h := Real.sin_lt_sum_of_pos hy (n := 5) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  unfold S9; linarith

theorem L_pi_sub (y : ℝ) : L (π - y) = sin y * (1 - cos y) := by
  unfold L; rw [Real.sin_pi_sub, Real.cos_pi_sub]; ring

/-- The common step: a polynomial inequality gives a bound for `s_n` through `s_est`. -/
theorem step {n : ℕ} (hn : 21 ≤ n) {α r κ y : ℝ} (hα : 0 < α) (_hr : 0 ≤ r) (hκ : 0 ≤ κ) (y0 : 0 < y) (y1 : y < 3)
    (h : 0 < (α * (y / 2 + 1 / 43) - r - κ * (S9 y * (1 - C10 y))) * C10 (y / 2) - α * (2 / 43)) :
    r + κ * L (π - y) < α * s n (π - y) := by
  have hC : 0 < C10 (y / 2) := by
    have := chk_sound 8 Ech_ok (by norm_num) (c := y) (by push_cast; linarith) (by push_cast; linarith)
    rw [Ech_ev] at this
    exact (mul_pos_iff_of_pos_left (by norm_num)).1 this
  have hc := C10_le (y / 2)
  have hy := pi_gt_three
  have hL : L (π - y) ≤ S9 y * (1 - C10 y) := by
    rw [L_pi_sub]
    have h1 := le_S9 y0
    have h2 := C10_le y
    have h3 : 0 ≤ sin y := sin_nonneg_of_nonneg_of_le_pi y0.le (by linarith)
    have h4 := cos_le_one y
    have h5 : 0 ≤ S9 y := h3.trans h1
    calc sin y * (1 - cos y) ≤ S9 y * (1 - cos y) := mul_le_mul_of_nonneg_right h1 (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) h5
  set X := α * (y / 2 + 1 / 43) - r - κ * (S9 y * (1 - C10 y)) with hX
  have hX0 : 0 < X := by
    have : 0 < X * C10 (y / 2) := by linarith [mul_pos hα (show (0:ℝ) < 2 / 43 by norm_num)]
    exact (mul_pos_iff_of_pos_right hC).1 this
  have hcp : 0 < cos (y / 2) := lt_of_lt_of_le hC hc
  have h5 : α * (2 / 43) / cos (y / 2) < X := by
    rw [div_lt_iff₀ hcp]
    nlinarith [mul_le_mul_of_nonneg_left hc hX0.le]
  have h6 := (abs_le.1 (s_est n (t := π - y) (by linarith) (by linarith))).1
  rw [show (π - y) / 2 = π / 2 - y / 2 by ring, Real.sin_pi_div_two_sub] at h6
  have h7 : 1 / ((n : ℝ) + 1 / 2) ≤ 2 / 43 := by
    have : (21 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h8 : 1 ≤ 1 / cos (y / 2) := by rw [le_div_iff₀ hcp]; linarith [cos_le_one (y / 2)]
  have h9 : 1 / ((n : ℝ) + 1 / 2) * (1 / cos (y / 2) - 1 / 2) ≤ 2 / 43 * (1 / cos (y / 2) - 1 / 2) := by
    gcongr; linarith
  have h10 : y / 2 - 2 / 43 * (1 / cos (y / 2) - 1 / 2) ≤ s n (π - y) := by linarith
  have h11 := mul_le_mul_of_nonneg_left h10 hα.le
  have h12 := mul_le_mul_of_nonneg_left hL hκ
  have e : α * (y / 2 - 2 / 43 * (1 / cos (y / 2) - 1 / 2)) = α * (y / 2 + 1 / 43) - α * (2 / 43) / cos (y / 2) := by
    field_simp; ring
  rw [e] at h11
  linarith

theorem near_pi {n : ℕ} (hn : 21 ≤ n) {y : ℝ} (y0 : 0 ≤ y) (hy : ((n : ℝ) + 1 / 2) * y ≤ π / 2) :
    3 / 10 * y ^ 3 ≤ s n (π - y) := by
  set N : ℝ := (n : ℝ) + 1 / 2 with hN
  have hn' : (21 : ℝ) ≤ n := by exact_mod_cast hn
  have hN1 : 21.5 ≤ N := by rw [hN]; linarith
  have hp := pi_gt_three
  have hp4 := pi_lt_d2
  have hyb : y ≤ 0.1 := by nlinarith
  let F : ℝ → ℝ := fun u => s n u - 3 / 10 * (π - u) ^ 3
  let F' : ℝ → ℝ := fun u => ∑ k ∈ range n, cos (((k : ℝ) + 1) * u) + 9 / 10 * (π - u) ^ 2
  have hd : ∀ u, HasDerivAt F (F' u) u := by
    intro u
    have e := (hasDerivAt_s n u).sub ((((hasDerivAt_id u).const_sub π).pow 3).const_mul (3 / 10))
    refine e.congr_deriv ?_
    simp only [F', id]; push_cast; ring
  have ha : AntitoneOn F (Set.Icc (π - y) π) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := F') (convex_Icc _ _)
      (fun u _ => (hd u).continuousAt.continuousWithinAt) (fun u _ => (hd u).hasDerivWithinAt) ?_
    intro u hu
    have hu' := interior_subset hu
    set v := π - u with hv
    have v0 : 0 ≤ v := by linarith [hu'.2]
    have v1 : v ≤ y := by linarith [hu'.1]
    have hNv : N * v ≤ π / 2 := le_trans (by gcongr) hy
    have hNv0 : 0 ≤ N * v := by positivity
    have hD := dirichlet n u
    rw [← hN] at hD
    have e1 : sin (u / 2) = cos (v / 2) := by
      rw [← Real.sin_pi_div_two_sub]; congr 1; rw [hv]; ring
    have e2 : sin (N * u) = (-1) ^ n * cos (N * v) := by
      rw [show N * u = N * π - N * v by rw [hv]; ring, Real.sin_sub,
        show sin (N * π) = (-1) ^ n from sin_Npi n, show cos (N * π) = 0 from cos_Npi n]; ring
    have h1 : 0 ≤ cos (N * v) := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hNv
    have h2 : cos (N * v) ≤ 1 - 92 * v ^ 2 := by
      have := cos_le_one_sub_mul_cos_sq (x := N * v) (by rw [abs_of_nonneg hNv0]; linarith)
      have h3 : (1 / 5 : ℝ) ≤ 2 / π ^ 2 := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
      have h4 : (462 : ℝ) ≤ N ^ 2 := by nlinarith
      have h5 : 1 / 5 * (462 * v ^ 2) ≤ 2 / π ^ 2 * (N * v) ^ 2 := by
        rw [mul_pow]; gcongr
      nlinarith [sq_nonneg v]
    have h3 : 1 - (v / 2) ^ 2 / 2 ≤ cos (v / 2) := one_sub_sq_div_two_le_cos
    have h6 : sin (N * u) ≤ cos (N * v) := by
      rw [e2]
      rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h] <;> linarith
    have hv2 : v ^ 2 ≤ 0.01 := by nlinarith
    have hcpos : 0 < cos (v / 2) := by nlinarith
    rw [e1] at hD
    have h7 : 2 * cos (v / 2) * F' u ≤ 0 := by
      simp only [F']
      rw [mul_add, hD, ← hv]
      have : cos (v / 2) ≤ 1 := cos_le_one _
      nlinarith [sq_nonneg v]
    by_contra hcon
    push Not at hcon
    nlinarith [mul_pos hcpos hcon]
  have h := ha (Set.left_mem_Icc.2 (by linarith)) (Set.right_mem_Icc.2 (by linarith)) (by linarith)
  simp only [F, s_pi] at h
  ring_nf at h ⊢
  linarith

theorem s_ge_large {n : ℕ} (hn : 21 ≤ n) {x : ℝ} (x0 : 0 < x) (x1 : x < π) : 3 / 5 * L x ≤ s n x := by
  have hn' : (21 : ℝ) ≤ n := by exact_mod_cast hn
  have hp := pi_gt_d2
  have hp4 := pi_lt_d2
  have hs0 := sin_pos_of_pos_of_lt_pi x0 x1
  have hL0 : 0 ≤ L x := by unfold L; have := neg_one_le_cos x; exact mul_nonneg hs0.le (by linarith)
  rcases le_or_gt ((n : ℝ) * x) π with ha | ha
  · -- all terms are nonnegative
    have h2 : s 2 x = L x := by
      simp only [s, L, sum_range_succ, range_zero, sum_empty]
      norm_num
      rw [Real.sin_two_mul]; ring
    have h3 : s 2 x ≤ s n x := by
      refine sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun k hk _ => ?_
      have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast (mem_range.1 hk)
      refine div_nonneg (sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_) (by positivity)
      calc ((k : ℝ) + 1) * x ≤ n * x := by gcongr
        _ ≤ π := ha
    linarith
  rcases le_or_gt x (3 / 10) with hb | hb
  · have h1 := (abs_le.1 (s_est n x0 x1.le)).1
    have h2 := jordan_half x0 x1.le
    have h3 : 1 / ((n : ℝ) + 1 / 2) * (1 / sin (x / 2) - 1 / 2) ≤ 1 := by
      calc 1 / ((n : ℝ) + 1 / 2) * (1 / sin (x / 2) - 1 / 2) ≤ 1 / ((n : ℝ) + 1 / 2) * (π / x) := by gcongr; linarith
        _ = π / (((n : ℝ) + 1 / 2) * x) := by field_simp
        _ ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    have h4 : L x ≤ 2 * x := by
      unfold L; have := cos_le_one x; have := sin_le x0.le; nlinarith [neg_one_le_cos x]
    linarith
  obtain ⟨y, rfl⟩ : ∃ y, x = π - y := ⟨π - x, by ring⟩
  have y0 : 0 < y := by linarith
  have hLy : L (π - y) ≤ y ^ 3 / 2 := by
    rw [L_pi_sub]
    have h1 := sin_le y0.le
    have h2 : 1 - y ^ 2 / 2 ≤ cos y := one_sub_sq_div_two_le_cos
    have h3 : 0 ≤ sin y := sin_nonneg_of_nonneg_of_le_pi y0.le (by linarith)
    have h4 := cos_le_one y
    calc sin y * (1 - cos y) ≤ y * (y ^ 2 / 2) := by gcongr; linarith
      _ = _ := by ring
  rcases le_or_gt (3 / 10) y with hc | hc
  · have h := chk_sound 8 Efar_ok (by norm_num) (c := y) (by push_cast; linarith) (by push_cast; linarith)
    rw [Efar_ev] at h
    have := step hn (α := 1) (r := 0) (κ := 3 / 5) one_pos le_rfl (by norm_num) y0 (by linarith)
      ((mul_pos_iff_of_pos_left (by norm_num)).1 h)
    linarith
  rcases le_or_gt (((n : ℝ) + 1 / 2) * y) (π / 2) with he | he
  · have := near_pi hn y0.le he
    linarith
  · have h1 := (abs_le.1 (s_est n (t := π - y) (by linarith) (by linarith))).1
    rw [show (π - y) / 2 = π / 2 - y / 2 by ring, Real.sin_pi_div_two_sub] at h1
    have h2 : 1 - (y / 2) ^ 2 / 2 ≤ cos (y / 2) := one_sub_sq_div_two_le_cos
    have hcp : 0 < cos (y / 2) := by nlinarith
    have h3 : 1 / cos (y / 2) ≤ 1.02 := by
      rw [div_le_iff₀ hcp]; nlinarith
    have h3' : 1 ≤ 1 / cos (y / 2) := by rw [le_div_iff₀ hcp]; linarith [cos_le_one (y / 2)]
    have h4 : 1 / ((n : ℝ) + 1 / 2) ≤ 0.64 * y := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have h5 : 1 / ((n : ℝ) + 1 / 2) * (1 / cos (y / 2) - 1 / 2) ≤ 0.64 * y * 0.52 := by
      gcongr <;> linarith
    have h6 : y ^ 3 ≤ 0.09 * y := by nlinarith [mul_pos y0 y0]
    linarith

/-- The middle range for `n ≥ 21`. -/
theorem mid_large {n : ℕ} (hn : 21 ≤ n) {x : ℝ} (h1 : π / 3 ≤ x) (h2 : x ≤ 2 * π / 3) :
    1082 / 10000 + 1 / 2 * L x < 88 / 100 * s n x := by
  have hp := pi_gt_d2
  have hp4 := pi_lt_d2
  obtain ⟨y, rfl⟩ : ∃ y, x = π - y := ⟨π - x, by ring⟩
  have h := chk_sound 8 Emid_ok (by norm_num) (c := y) (by push_cast; linarith) (by push_cast; linarith)
  rw [Emid_ev] at h
  exact step hn (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith)
    ((mul_pos_iff_of_pos_left (by norm_num)).1 h)
end SineSum
