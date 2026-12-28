import Cutoffs.NestFail
import SineSum.Main
/-! Lower bounds for s_n(m x) on cells of the grid π/630. -/
open Real Finset
namespace SineSum.Cells
open SineSum.Nest (P P_pos lo0 lo0_spec)
theorem lo_sin {k : ℕ} (h : k ≤ 630) : (lo0 k : ℝ)/P ≤ sin (k*(π/1260)) := lo0_spec k h
theorem lo_cos {k : ℕ} (h : k ≤ 630) : (lo0 (630-k) : ℝ)/P ≤ cos (k*(π/1260)) := by
  have := lo0_spec (630-k) (by omega)
  rwa [Nat.cast_sub h, show (((630:ℕ):ℝ) - k)*(π/1260) = π/2 - k*(π/1260) by push_cast; ring, sin_pi_div_two_sub] at this
def BP : ℕ := 27245*P/10000 + 1
theorem BP_spec (n : ℕ) (t : ℝ) : -(BP:ℝ)/P ≤ s n t := by
  have h1 := (abs_le.1 (abs_s_le n t)).1
  have h2 : ((27245*P : ℕ):ℝ) < (10000:ℕ) * ((27245*P/10000 + 1 : ℕ):ℝ) := by exact_mod_cast Nat.lt_mul_div_succ _ (by norm_num)
  refine le_trans ?_ h1
  rw [div_le_iff₀ P_pos]; unfold BP B; push_cast at h2 ⊢; linarith
theorem s_nn {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ π) : 0 ≤ s n t := by
  rcases h0.eq_or_lt with rfl | h0
  · rw [s_zero]
  rcases h1.eq_or_lt with rfl | h1
  · rw [s_pi]
  exact (s_pos hn h0 h1).le
theorem qm {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 3/4) : a^3*(1-a) ≤ b^3*(1-b) := by
  have e : b^3*(1-b) - a^3*(1-a) = (b-a)*((b^2+a*b+a^2) - (a+b)*(a^2+b^2)) := by ring
  have h : 0 ≤ (b^2+a*b+a^2) - (a+b)*(a^2+b^2) := by
    nlinarith [sq_nonneg (a-b), mul_nonneg (sq_nonneg a) (sub_nonneg.2 (hab.trans hb)), mul_nonneg (sq_nonneg b) (sub_nonneg.2 hb),
      mul_nonneg (mul_nonneg ha (ha.trans hab)) (add_nonneg (sub_nonneg.2 (hab.trans hb)) (sub_nonneg.2 hb))]
  nlinarith [mul_nonneg (sub_nonneg.2 hab) h]
theorem qm' {a b : ℝ} (ha : 3/4 ≤ a) (hab : a ≤ b) : b^3*(1-b) ≤ a^3*(1-a) := by
  obtain ⟨x, rfl⟩ : ∃ x, a = 3/4 + x := ⟨a-3/4, by ring⟩
  obtain ⟨y, rfl⟩ : ∃ y, b = 3/4 + x + y := ⟨b-(3/4+x), by ring⟩
  have x0 : 0 ≤ x := by linarith
  have y0 : 0 ≤ y := by linarith
  have e : (3/4+x)^3*(1-(3/4+x)) - (3/4+x+y)^3*(1-(3/4+x+y)) = y*(9/4*x + 9/8*y + 6*x^2 + 6*x*y + 2*y^2 + 4*x^3+6*x^2*y+4*x*y^2+y^3) := by ring
  have : 0 ≤ y*(9/4*x + 9/8*y + 6*x^2 + 6*x*y + 2*y^2 + 4*x^3+6*x^2*y+4*x*y^2+y^3) := by positivity
  linarith
/-- 4 sin h cos³h increases on [0, π/6] -/
theorem mL {h k : ℝ} (h0 : 0 ≤ h) (hk : h ≤ k) (k1 : k ≤ π/6) : 4*sin h*cos h^3 ≤ 4*sin k*cos k^3 := by
  have hp := pi_pos
  have sk : 0 ≤ sin k := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have ck : 0 ≤ cos k := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  have cc : cos k ≤ cos h := cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) hk
  have c3 : √3/2 ≤ cos k := by rw [← cos_pi_div_six]; exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) k1
  have c4 : 3/4 ≤ cos k^2 := by
    have : (√3/2)^2 = 3/4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [← this]; exact pow_le_pow_left₀ (by positivity) c3 2
  have q := qm' c4 (pow_le_pow_left₀ ck cc 2)
  have s1 := sin_sq h; have s2 := sin_sq k
  apply le_of_sq_le_sq _ (by positivity)
  have e1 : (4*sin h*cos h^3)^2 = 16*((cos h^2)^3*(1-cos h^2)) := by rw [← s1]; ring
  have e2 : (4*sin k*cos k^3)^2 = 16*((cos k^2)^3*(1-cos k^2)) := by rw [← s2]; ring
  rw [e1, e2]; linarith
/-- 4 sin³h cos h increases on [0, π/3] -/
theorem mR {h k : ℝ} (h0 : 0 ≤ h) (hk : h ≤ k) (k1 : k ≤ π/3) : 4*sin h^3*cos h ≤ 4*sin k^3*cos k := by
  have hp := pi_pos
  have sh : 0 ≤ sin h := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have sk : 0 ≤ sin k := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have ck : 0 ≤ cos k := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  have cc : sin h ≤ sin k := sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hk
  have c3 : sin k ≤ √3/2 := by rw [← sin_pi_div_three]; exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) k1
  have c4 : sin k^2 ≤ 3/4 := by
    have : (√3/2)^2 = 3/4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [← this]; exact pow_le_pow_left₀ sk c3 2
  have q := qm (sq_nonneg (sin h)) (pow_le_pow_left₀ sh cc 2) c4
  have s1 := cos_sq' h; have s2 := cos_sq' k
  apply le_of_sq_le_sq _ (by positivity)
  have e1 : (4*sin h^3*cos h)^2 = 16*((sin h^2)^3*(1-sin h^2)) := by rw [← s1]; ring
  have e2 : (4*sin k^3*cos k)^2 = 16*((sin k^2)^3*(1-sin k^2)) := by rw [← s2]; ring
  rw [e1, e2]; linarith
theorem L_half (u : ℝ) : L u = 4*sin (u/2)*cos (u/2)^3 := by
  unfold L; have h1 := sin_two_mul (u/2); have h2 := cos_two_mul (u/2)
  rw [show 2*(u/2) = u by ring] at h1 h2; rw [h1, h2]; ring
theorem L_halfR (z : ℝ) : L (π - z) = 4*sin (z/2)^3*cos (z/2) := by
  rw [L_half, show (π - z)/2 = π/2 - z/2 by ring, sin_pi_div_two_sub, cos_pi_div_two_sub]; ring
def tL (a b m : ℕ) : ℤ :=
  if 3*(m*b) ≤ 630 then ((12*lo0 (m*a)*lo0 (630-m*a)^3/(5*P^3) : ℕ) : ℤ) else if m*b ≤ 630 then 0 else -(BP:ℤ)
def tR (a b m : ℕ) : ℤ :=
  if 3*(m*b) ≤ 1260 then ((12*lo0 (m*a)^3*lo0 (630-m*a)/(5*P^3) : ℕ) : ℤ) else if m*b ≤ 630 then 0 else -(BP:ℤ)
theorem tL_spec {n a b m : ℕ} {x : ℝ} (hn : 2 ≤ n) (hm : 1 ≤ m) (ha : 1 ≤ a) (h0 : a*(π/630) ≤ x) (h1 : x ≤ b*(π/630)) :
    (tL a b m : ℝ)/P ≤ s n (m*x) := by
  have hp := pi_pos
  have hP := P_pos
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have a1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  have x0 : 0 < x := lt_of_lt_of_le (by positivity) h0
  have u0 : 0 < m*x := by positivity
  have u1 : m*x ≤ ((m*b:ℕ):ℝ)*(π/630) := by push_cast; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (by linarith)
  have u2 : ((m*a:ℕ):ℝ)*(π/630) ≤ m*x := by push_cast; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h0 (by linarith)
  unfold tL; split_ifs with c1 c2
  · have c1' : (3:ℝ)*((m*b:ℕ):ℝ) ≤ 630 := by exact_mod_cast c1
    have u3 : m*x ≤ π/3 := by nlinarith
    have hma : m*a ≤ 630 := by
      have h : ((m*a:ℕ):ℝ)*(π/630) ≤ 630*(π/630) := by nlinarith
      exact_mod_cast le_of_mul_le_mul_right h (by positivity)
    have hs := lo_sin hma; have hc := lo_cos hma
    have k0 : (0:ℝ) ≤ ((m*a:ℕ):ℝ)*(π/1260) := by positivity
    have mono := mL k0 (show ((m*a:ℕ):ℝ)*(π/1260) ≤ m*x/2 by linarith) (by linarith)
    rw [← L_half] at mono
    have g := s_ge hn u0 (by linarith)
    have p1 : ((lo0 (m*a):ℕ):ℝ)/P*(((lo0 (630-m*a):ℕ):ℝ)/P)^3 ≤ sin (((m*a:ℕ):ℝ)*(π/1260))*cos (((m*a:ℕ):ℝ)*(π/1260))^3 :=
      mul_le_mul hs (pow_le_pow_left₀ (by positivity) hc 3) (by positivity) (le_trans (by positivity) hs)
    have d : ((12*lo0 (m*a)*lo0 (630-m*a)^3/(5*P^3) : ℕ):ℝ) ≤ ((12*lo0 (m*a)*lo0 (630-m*a)^3:ℕ):ℝ)/((5*P^3:ℕ):ℝ) := Nat.cast_div_le
    rw [Int.cast_natCast]
    have d2 : ((12*lo0 (m*a)*lo0 (630-m*a)^3:ℕ):ℝ)/((5*P^3:ℕ):ℝ)/P = 12/5*(((lo0 (m*a):ℕ):ℝ)/P*(((lo0 (630-m*a):ℕ):ℝ)/P)^3) := by
      push_cast; field_simp
    have := div_le_div_of_nonneg_right d hP.le
    rw [d2] at this; linarith
  · have c2' : ((m*b:ℕ):ℝ) ≤ 630 := by exact_mod_cast c2
    simp only [Int.cast_zero, zero_div]; exact s_nn hn u0.le (by nlinarith)
  · push_cast; exact BP_spec n _
theorem tR_spec {n a b m : ℕ} {z : ℝ} (hn : 2 ≤ n) (hm : 1 ≤ m) (ha : 1 ≤ a) (h0 : a*(π/630) ≤ z) (h1 : z ≤ b*(π/630)) :
    (tR a b m : ℝ)/P ≤ s n (π - m*z) := by
  have hp := pi_pos
  have hP := P_pos
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have a1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  have x0 : 0 < z := lt_of_lt_of_le (by positivity) h0
  have u0 : 0 < m*z := by positivity
  have u1 : m*z ≤ ((m*b:ℕ):ℝ)*(π/630) := by push_cast; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (by linarith)
  have u2 : ((m*a:ℕ):ℝ)*(π/630) ≤ m*z := by push_cast; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h0 (by linarith)
  unfold tR; split_ifs with c1 c2
  · have c1' : (3:ℝ)*((m*b:ℕ):ℝ) ≤ 1260 := by exact_mod_cast c1
    have u3 : m*z ≤ 2*π/3 := by nlinarith
    have hma : m*a ≤ 630 := by
      have h : ((m*a:ℕ):ℝ)*(π/630) ≤ 630*(π/630) := by nlinarith
      exact_mod_cast le_of_mul_le_mul_right h (by positivity)
    have hs := lo_sin hma; have hc := lo_cos hma
    have k0 : (0:ℝ) ≤ ((m*a:ℕ):ℝ)*(π/1260) := by positivity
    have mono := mR k0 (show ((m*a:ℕ):ℝ)*(π/1260) ≤ m*z/2 by linarith) (by linarith)
    rw [← L_halfR] at mono
    have g := s_ge hn (show 0 < π - m*z by linarith) (by linarith)
    have p1 : (((lo0 (m*a):ℕ):ℝ)/P)^3*(((lo0 (630-m*a):ℕ):ℝ)/P) ≤ sin (((m*a:ℕ):ℝ)*(π/1260))^3*cos (((m*a:ℕ):ℝ)*(π/1260)) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hs 3) hc (by positivity) (pow_nonneg (le_trans (by positivity) hs) 3)
    have d : ((12*lo0 (m*a)^3*lo0 (630-m*a)/(5*P^3) : ℕ):ℝ) ≤ ((12*lo0 (m*a)^3*lo0 (630-m*a):ℕ):ℝ)/((5*P^3:ℕ):ℝ) := Nat.cast_div_le
    rw [Int.cast_natCast]
    have d2 : ((12*lo0 (m*a)^3*lo0 (630-m*a):ℕ):ℝ)/((5*P^3:ℕ):ℝ)/P = 12/5*((((lo0 (m*a):ℕ):ℝ)/P)^3*(((lo0 (630-m*a):ℕ):ℝ)/P)) := by
      push_cast; field_simp
    have := div_le_div_of_nonneg_right d hP.le
    rw [d2] at this; linarith
  · have c2' : ((m*b:ℕ):ℝ) ≤ 630 := by exact_mod_cast c2
    simp only [Int.cast_zero, zero_div]; exact s_nn hn (by nlinarith) (by linarith)
  · push_cast; exact BP_spec n _
end SineSum.Cells
#print axioms SineSum.Cells.tL_spec
#print axioms SineSum.Cells.tR_spec
