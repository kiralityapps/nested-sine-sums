import Cutoffs.Ends
/-! The middle, n ≥ 31, away from the dip just left of 2π/3. -/
open Real Finset
namespace SineSum.Fin
open SineSum.Nest (P P_pos lo0 A)
open SineSum.W (gs ρ hρ)
open SineSum.Cells
theorem s_low {n : ℕ} (hn : 31 ≤ n) {v σ : ℝ} (v0 : 0 < v) (v1 : v < 2*π) (σ0 : 0 < σ) (hσ : σ ≤ sin (v/2)) :
    (π - v)/2 - (1/σ - 1/2)/(63/2) ≤ s n v := by
  have hn' : (31:ℝ) ≤ n := by exact_mod_cast hn
  have key : ∀ w : ℝ, 0 < w → w ≤ π → σ ≤ sin (w/2) → |s n w - (π - w)/2| ≤ (1/σ - 1/2)/(63/2) := by
    intro w w0 w1 hw
    refine (s_est n w0 w1).trans ?_
    have a : 1/sin (w/2) ≤ 1/σ := one_div_le_one_div_of_le σ0 hw
    have b : 1 ≤ 1/sin (w/2) := by rw [le_div_iff₀ (by linarith)]; linarith [sin_le_one (w/2)]
    rw [one_div_mul_eq_div]
    exact div_le_div₀ (by linarith) (by linarith) (by norm_num) (by linarith)
  rcases le_total v π with h | h
  · have := (abs_le.1 (key v v0 h hσ)).1; linarith
  · have e1 : s n v = -s n (2*π - v) := by
      rw [← s_neg, ← s_add_int n (-(2*π - v)) 1]; congr 1; push_cast; ring
    have e2 : sin ((2*π - v)/2) = sin (v/2) := by rw [show (2*π - v)/2 = π - v/2 by ring, sin_pi_sub]
    have := (abs_le.1 (key (2*π - v) (by linarith) (by linarith) (by rw [e2]; exact hσ))).2
    rw [e1]; linarith
def sf (u : ℕ) : ℕ := lo0 (min u (1260-u))
theorem sf_spec {u : ℕ} (h : u ≤ 1260) : (sf u : ℝ)/P ≤ sin (u*(π/1260)) := by
  unfold sf
  rcases le_total u 630 with h1 | h1
  · rw [min_eq_left (by omega)]; exact lo_sin h1
  · rw [min_eq_right (by omega)]
    have := lo_sin (k := 1260-u) (by omega)
    rwa [Nat.cast_sub h, show (((1260:ℕ):ℝ) - u)*(π/1260) = π - u*(π/1260) by push_cast; ring, sin_pi_sub] at this
def tail (s : ℕ) : ℕ := (2*P*P - s*P)/(63*s) + 1
def T20 : ℕ := 1260*10^20
def mv (s u1 : ℕ) : ℤ :=
  if u1 ≤ 630 then (if s = 0 then 0 else max 0 (((630-u1)*A*P/T20 : ℕ) - (tail s : ℤ)))
  else if s = 0 then -(BP:ℤ) else -(((u1-630)*(A+1)*P/T20 + 1 : ℕ):ℤ) - (tail s : ℤ)
def midt (u0 u1 : ℕ) : ℤ := if 1260 < u1 then -(BP:ℤ) else mv (min (sf u0) (sf u1)) u1
def tM (a b m : ℕ) : ℤ := midt (m*a - 1260*(m*a/1260)) (m*b - 1260*(m*a/1260))
theorem tail_spec {s : ℕ} (hs : 0 < s) : (1/((s:ℝ)/P) - 1/2)/(63/2) ≤ (tail s : ℝ)/P := by
  have hP := P_pos
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have h := Nest.up_div (2*P*P) (s*P) (63*s) (by omega)
  rw [le_div_iff₀ hP]; unfold tail
  refine le_trans (le_of_eq ?_) h
  push_cast; field_simp
theorem mv_spec {n : ℕ} (hn : 31 ≤ n) {s u1 : ℕ} {v : ℝ} (v0 : 0 ≤ v) (hu : v ≤ u1*(π/630)) (u2 : u1 ≤ 1260)
    (hs : (s:ℝ)/P ≤ sin (v/2)) : (mv s u1 : ℝ)/P ≤ SineSum.s n v := by
  have hP := P_pos; have hp := pi_pos
  have u2' : (u1:ℝ) ≤ 1260 := by exact_mod_cast u2
  have v2 : v ≤ 2*π := by nlinarith
  have T0 : (0:ℝ) < T20 := by norm_num [T20]
  have pi1 : (A:ℝ)/10^20 ≤ π := le_trans (by norm_num [A]) pi_gt_d20.le
  have pi2 : π ≤ ((A+1 : ℕ):ℝ)/10^20 := le_trans pi_lt_d20.le (by norm_num [A])
  have eT : (T20:ℝ) = 1260*10^20 := by norm_num [T20]
  have base : 0 < s → (((630:ℝ) - u1)*(π/1260) - (tail s : ℝ)/P ≤ SineSum.s n v) := by
    intro s0
    have s0' : (0:ℝ) < s := by exact_mod_cast s0
    have σ0 : (0:ℝ) < (s:ℝ)/P := by positivity
    have h1 : 0 < v := by
      rcases v0.eq_or_lt with h | h
      · rw [← h, zero_div, sin_zero] at hs; linarith
      · exact h
    have h2 : v < 2*π := by
      rcases v2.eq_or_lt with h | h
      · rw [h, show 2*π/2 = π by ring, sin_pi] at hs; linarith
      · exact h
    have := s_low hn h1 h2 σ0 hs
    have t := tail_spec s0
    linarith
  unfold mv; split_ifs with c1 c2 c3
  · simp only [Int.cast_zero, zero_div]
    have : (u1:ℝ) ≤ 630 := by exact_mod_cast c1
    exact s_nn (by omega) v0 (by nlinarith)
  · have c1' : (u1:ℝ) ≤ 630 := by exact_mod_cast c1
    have nn := s_nn (n := n) (by omega) v0 (show v ≤ π by nlinarith)
    have b := base (Nat.pos_of_ne_zero c2)
    rw [div_le_iff₀ hP, Int.cast_max, Int.cast_zero]
    refine max_le (by positivity) ?_
    have d : (((630-u1)*A*P/T20 : ℕ):ℝ) ≤ (((630-u1)*A*P : ℕ):ℝ)/T20 := Nat.cast_div_le
    have e : (((630-u1)*A*P : ℕ):ℝ)/T20 ≤ ((630:ℝ)-u1)*(π/1260)*P := by
      rw [eT, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub c1]
      have : ((630:ℝ)-u1)*((A:ℝ)/10^20)*P ≤ ((630:ℝ)-u1)*π*P := by
        apply mul_le_mul_of_nonneg_right _ hP.le; exact mul_le_mul_of_nonneg_left pi1 (by linarith)
      calc _ = ((630:ℝ)-u1)*((A:ℝ)/10^20)*P/1260 := by push_cast; field_simp
        _ ≤ ((630:ℝ)-u1)*π*P/1260 := by linarith
        _ = _ := by ring
    have b2 := mul_le_mul_of_nonneg_right b hP.le
    rw [sub_mul, div_mul_cancel₀ _ hP.ne'] at b2
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]; linarith
  · push_cast; exact BP_spec n _
  · have c1' : 630 ≤ u1 := by omega
    have c1r : (630:ℝ) ≤ u1 := by exact_mod_cast c1'
    have b := base (Nat.pos_of_ne_zero c3)
    have d : (((u1-630)*(A+1)*P : ℕ):ℝ) < (T20:ℝ)*(((u1-630)*(A+1)*P/T20 + 1 : ℕ):ℝ) := by exact_mod_cast Nat.lt_mul_div_succ _ (by norm_num [T20])
    have e : ((u1:ℝ)-630)*(π/1260)*P ≤ (((u1-630)*(A+1)*P/T20 + 1 : ℕ):ℝ) := by
      rw [← mul_le_mul_iff_right₀ T0]
      refine le_trans ?_ d.le
      rw [eT, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub c1']
      have : ((u1:ℝ)-630)*π*P ≤ ((u1:ℝ)-630)*(((A+1 : ℕ):ℝ)/10^20)*P := by
        apply mul_le_mul_of_nonneg_right _ hP.le; exact mul_le_mul_of_nonneg_left pi2 (by linarith)
      calc _ = ((u1:ℝ)-630)*π*P*10^20 := by ring
        _ ≤ ((u1:ℝ)-630)*(((A+1 : ℕ):ℝ)/10^20)*P*10^20 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = _ := by push_cast; field_simp
    have b2 := mul_le_mul_of_nonneg_right b hP.le
    rw [sub_mul, div_mul_cancel₀ _ hP.ne'] at b2
    rw [div_le_iff₀ hP, Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_natCast]; linarith
theorem tM_spec {n a b m : ℕ} {x : ℝ} (hn : 31 ≤ n) (hm : 1 ≤ m) (h0 : a*(π/630) ≤ x) (h1 : x ≤ b*(π/630)) :
    (tM a b m : ℝ)/P ≤ s n (m*x) := by
  have hp := pi_pos
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hab : a ≤ b := by
    have := h0.trans h1; exact_mod_cast le_of_mul_le_mul_right this (by positivity)
  unfold tM
  have hq : 1260*(m*a/1260) ≤ m*a := Nat.mul_div_le _ _
  have hq2 : 1260*(m*a/1260) ≤ m*b := hq.trans (Nat.mul_le_mul_left m hab)
  generalize m*a/1260 = q at hq hq2 ⊢
  have e : s n (m*x) = s n (m*x - q*(2*π)) := by
    rw [← s_add_int n (m*x - q*(2*π)) q]; congr 1; push_cast; ring
  have w0 : ((m*a - 1260*q : ℕ):ℝ)*(π/630) ≤ m*x - q*(2*π) := by
    rw [Nat.cast_sub hq]; push_cast; have := mul_le_mul_of_nonneg_left h0 (by linarith : (0:ℝ) ≤ m); linarith
  have w1 : m*x - q*(2*π) ≤ ((m*b - 1260*q : ℕ):ℝ)*(π/630) := by
    rw [Nat.cast_sub hq2]; push_cast; have := mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ m); linarith
  rw [e]; generalize m*x - q*(2*π) = v at w0 w1 ⊢
  generalize m*a - 1260*q = u0 at w0 ⊢
  generalize m*b - 1260*q = u1 at w1 ⊢
  unfold midt; split_ifs with c
  · push_cast; exact BP_spec n _
  · have c' : u1 ≤ 1260 := by omega
    have c'' : (u1:ℝ) ≤ 1260 := by exact_mod_cast c'
    have u00 : (0:ℝ) ≤ (u0:ℝ)*(π/1260) := by positivity
    have c0 : u0 ≤ 1260 := by
      have : (u0:ℝ)*(π/630) ≤ 1260*(π/630) := (w0.trans w1).trans (by nlinarith)
      exact_mod_cast le_of_mul_le_mul_right this (by positivity)
    have c00 : (u0:ℝ) ≤ 1260 := by exact_mod_cast c0
    refine mv_spec hn (by linarith) w1 c' ?_
    have hc := strictConcaveOn_sin_Icc.concaveOn.min_le_of_mem_Icc (x := (u0:ℝ)*(π/1260)) (y := (u1:ℝ)*(π/1260)) (z := v/2)
      ⟨u00, by nlinarith⟩ ⟨by positivity, by nlinarith⟩ ⟨by linarith, by linarith⟩
    refine le_trans ?_ hc
    rw [Nat.cast_min, ← min_div_div_right P_pos.le]
    exact min_le_min (sf_spec c0) (sf_spec c')
theorem cM {a b : ℕ} (hok : gs.all (okc (tM a b)) = true) {n : ℕ} (hn : 31 ≤ n) {x : ℝ} (h0 : a*(π/630) ≤ x) (h : x ≤ b*(π/630))
    {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ 36) : 0 < SS r n x :=
  pos_of_ok hok (fun j => tM_spec hn (by omega) h0 h) h1 h2
theorem m1 : gs.all (okc (tM 202 306)) = true := by decide +kernel
theorem m2 : gs.all (okc (tM 306 358)) = true := by decide +kernel
theorem m3 : gs.all (okc (tM 358 384)) = true := by decide +kernel
theorem m4 : gs.all (okc (tM 384 397)) = true := by decide +kernel
theorem m5 : gs.all (okc (tM 397 410)) = true := by decide +kernel
theorem m6 : gs.all (okc (tM 420 482)) = true := by decide +kernel
theorem m7 : gs.all (okc (tM 482 513)) = true := by decide +kernel
theorem m8 : gs.all (okc (tM 513 545)) = true := by decide +kernel
theorem mid_left {n : ℕ} (hn : 31 ≤ n) {x : ℝ} (x0 : (202:ℕ)*(π/630) ≤ x) (x1 : x ≤ (410:ℕ)*(π/630)) {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ 36) : 0 < SS r n x := by
  rcases le_total x ((306:ℕ)*(π/630)) with a | a
  · exact cM m1 hn x0 a h1 h2
  rcases le_total x ((358:ℕ)*(π/630)) with b | b
  · exact cM m2 hn a b h1 h2
  rcases le_total x ((384:ℕ)*(π/630)) with c | c
  · exact cM m3 hn b c h1 h2
  rcases le_total x ((397:ℕ)*(π/630)) with d | d
  · exact cM m4 hn c d h1 h2
  · exact cM m5 hn d x1 h1 h2
theorem mid_right {n : ℕ} (hn : 31 ≤ n) {x : ℝ} (x0 : (420:ℕ)*(π/630) ≤ x) (x1 : x ≤ (545:ℕ)*(π/630)) {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ 36) : 0 < SS r n x := by
  rcases le_total x ((482:ℕ)*(π/630)) with a | a
  · exact cM m6 hn x0 a h1 h2
  rcases le_total x ((513:ℕ)*(π/630)) with b | b
  · exact cM m7 hn a b h1 h2
  · exact cM m8 hn b x1 h1 h2
end SineSum.Fin
#print axioms SineSum.Fin.mid_left
#print axioms SineSum.Fin.mid_right
