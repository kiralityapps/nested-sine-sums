import Cutoffs.Mid
import Cutoffs.SiL
/-! The dip: x = 2π/3 - ε, 0 < ε ≤ π/63, n ≥ 31. -/
open Real Finset
namespace SineSum.Fin
open SineSum.W (W D D_pos gs V ρ hρ)
open SineSum.EndK
theorem s_lowN {n : ℕ} {v σ : ℝ} (v0 : 0 < v) (v1 : v < 2*π) (σ0 : 0 < σ) (hσ : σ ≤ sin (v/2)) :
    (π - v)/2 - (1/σ - 1/2)/((n:ℝ)+1/2) ≤ s n v := by
  have hN : (0:ℝ) < (n:ℝ)+1/2 := by positivity
  have key : ∀ w : ℝ, 0 < w → w ≤ π → σ ≤ sin (w/2) → |s n w - (π - w)/2| ≤ (1/σ - 1/2)/((n:ℝ)+1/2) := by
    intro w w0 w1 hw
    refine (s_est n w0 w1).trans ?_
    have a : 1/sin (w/2) ≤ 1/σ := one_div_le_one_div_of_le σ0 hw
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (by linarith) hN.le
  rcases le_total v π with h | h
  · have := (abs_le.1 (key v v0 h hσ)).1; linarith
  · have e1 : s n v = -s n (2*π - v) := by
      rw [← s_neg, ← s_add_int n (-(2*π - v)) 1]; congr 1; push_cast; ring
    have e2 : sin ((2*π - v)/2) = sin (v/2) := by rw [show (2*π - v)/2 = π - v/2 by ring, sin_pi_sub]
    have := (abs_le.1 (key (2*π - v) (by linarith) (by linarith) (by rw [e2]; exact hσ))).2
    rw [e1]; linarith
noncomputable def κ : ℝ := 6547006/10000000
theorem w3 : (8660254/10000000:ℝ) ≤ √3/2 := by
  have : (17320508/10000000:ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  linarith
/-- harmonics m = 3j+1 -/
theorem mod1 {n : ℕ} (hn : 31 ≤ n) (j : ℕ) {ε : ℝ} (e0 : 0 < ε) (hd : ((3*j+1:ℕ):ℝ)*ε ≤ 1) :
    52359877/100000000 - κ/((n:ℝ)+1/2) + 46/100*((3*j+1:ℕ):ℝ)*ε ≤ s n (((3*j+1:ℕ):ℝ)*(2*π/3 - ε)) := by
  have hn' : (31:ℝ) ≤ n := by exact_mod_cast hn
  have hN : (0:ℝ) < (n:ℝ)+1/2 := by positivity
  have hp := pi_gt_d20; have hp2 := pi_lt_d2
  have e : s n (((3*j+1:ℕ):ℝ)*(2*π/3 - ε)) = s n (2*π/3 - ((3*j+1:ℕ):ℝ)*ε) := by
    rw [← s_add_int n (2*π/3 - ((3*j+1:ℕ):ℝ)*ε) j]; congr 1; push_cast; ring
  have m0 : 0 < ((3*j+1:ℕ):ℝ)*ε := by positivity
  rw [e, mul_assoc]; generalize ((3*j+1:ℕ):ℝ)*ε = t at hd m0 ⊢
  set δ := t/2 with hδ
  have δ0 : 0 < δ := by positivity
  have δ1 : δ ≤ 1/2 := by linarith
  have hs : 1/(11547006/10000000 + 2*δ) ≤ sin ((2*π/3 - t)/2) := by
    rw [show (2*π/3 - t)/2 = π/3 - δ by rw [hδ]; ring, Real.sin_sub, sin_pi_div_three, cos_pi_div_three, div_le_iff₀ (by positivity)]
    have a1 := Real.one_sub_sq_div_two_le_cos (x := δ)
    have a2 := sin_le δ0.le
    have a3 : 8660254/10000000*(1-δ^2/2) - 1/2*δ ≤ √3/2*cos δ - 1/2*sin δ := by
      have : 8660254/10000000*(1-δ^2/2) ≤ √3/2*cos δ := mul_le_mul w3 a1 (by nlinarith) (by positivity)
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right a3 (by positivity))
    nlinarith [mul_nonneg δ0.le (sub_nonneg.2 δ1), mul_nonneg (mul_nonneg δ0.le δ0.le) (sub_nonneg.2 δ1)]
  have l := s_lowN (n := n) (v := 2*π/3 - t) (by linarith) (by linarith) (by positivity) hs
  rw [one_div_one_div] at l
  have q : (11547006/10000000 + 2*δ - 1/2)/((n:ℝ)+1/2) = κ/((n:ℝ)+1/2) + 2*δ/((n:ℝ)+1/2) := by unfold κ; rw [← add_div]; congr 1; ring
  have q2 : 2*δ/((n:ℝ)+1/2) ≤ 2*δ/(63/2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  rw [q] at l; linarith
/-- harmonics m = 3j+2 -/
theorem mod2 {n : ℕ} (j : ℕ) {ε : ℝ} (e0 : 0 < ε) (hd : ((3*j+2:ℕ):ℝ)*ε ≤ 2) :
    -(52359878/100000000) - κ/((n:ℝ)+1/2) + 46/100*((3*j+2:ℕ):ℝ)*ε ≤ s n (((3*j+2:ℕ):ℝ)*(2*π/3 - ε)) := by
  have hN : (0:ℝ) < (n:ℝ)+1/2 := by positivity
  have hp := pi_gt_d6; have hp2 := pi_lt_d20
  have e : s n (((3*j+2:ℕ):ℝ)*(2*π/3 - ε)) = s n (4*π/3 - ((3*j+2:ℕ):ℝ)*ε) := by
    rw [← s_add_int n (4*π/3 - ((3*j+2:ℕ):ℝ)*ε) j]; congr 1; push_cast; ring
  have m0 : 0 < ((3*j+2:ℕ):ℝ)*ε := by positivity
  rw [e, mul_assoc]; generalize ((3*j+2:ℕ):ℝ)*ε = t at hd m0 ⊢
  have hs : (8660254/10000000:ℝ) ≤ sin ((4*π/3 - t)/2) := by
    refine w3.trans ?_
    have hc := strictConcaveOn_sin_Icc.concaveOn.min_le_of_mem_Icc (x := π/3) (y := 2*π/3) (z := (4*π/3 - t)/2)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    rwa [show 2*π/3 = π - π/3 by ring, sin_pi_sub, min_self, sin_pi_div_three] at hc
  have l := s_lowN (n := n) (v := 4*π/3 - t) (by linarith) (by linarith) (by norm_num) hs
  have q : (1/(8660254/10000000:ℝ) - 1/2)/((n:ℝ)+1/2) ≤ κ/((n:ℝ)+1/2) := div_le_div_of_nonneg_right (by unfold κ; norm_num) hN.le
  linarith
/-- harmonics m = 3i, i odd -/
theorem mod0 {n : ℕ} {i : ℕ} (hi : Odd i) {ε : ℝ} (e0 : 0 < ε) (hd : ((3*i:ℕ):ℝ)*ε ≤ 6/5) :
    -Si (((3*i:ℕ):ℝ)*(((n:ℝ)+1/2)*ε)) + 46/100*((3*i:ℕ):ℝ)*ε ≤ s n (((3*i:ℕ):ℝ)*(2*π/3 - ε)) := by
  have e : s n (((3*i:ℕ):ℝ)*(2*π/3 - ε)) = -s n (((3*i:ℕ):ℝ)*ε) := by
    rw [← s_neg, ← s_add_int n (-(((3*i:ℕ):ℝ)*ε)) i]; congr 1; push_cast; ring
  have m0 : 0 ≤ ((3*i:ℕ):ℝ)*ε := by positivity
  have h := s_Si n m0 hd
  rw [e, show ((3*i:ℕ):ℝ)*(((n:ℝ)+1/2)*ε) = ((n:ℝ)+1/2)*(((3*i:ℕ):ℝ)*ε) by ring, mul_assoc]
  generalize ((3*i:ℕ):ℝ)*ε = t at *
  nlinarith
/-! the multiples of 3 together -/
noncomputable def Φ (a b c d T : ℝ) : ℝ := a*Si (3*T) + b*Si (9*T) + c*Si (15*T) + d*Si (21*T)
theorem abs_sin_nat (k : ℕ) (θ : ℝ) : |sin (k*θ)| ≤ k*|sin θ| := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show ((k+1:ℕ):ℝ)*θ = k*θ + θ by push_cast; ring, sin_add]
    have a := abs_cos_le_one θ; have b := abs_cos_le_one (k*θ)
    calc _ ≤ |sin (k*θ)*cos θ| + |cos (k*θ)*sin θ| := abs_add_le _ _
      _ ≤ |sin (k*θ)| * 1 + 1 * |sin θ| := by
        rw [abs_mul, abs_mul]; exact add_le_add (mul_le_mul_of_nonneg_left a (abs_nonneg _)) (mul_le_mul_of_nonneg_right b (abs_nonneg _))
      _ ≤ _ := by push_cast; linarith
theorem Φ_mono {a b c d T1 T2 : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (ha : 3*b+5*c+7*d ≤ a) (h0 : 0 ≤ T1) (h : T1 ≤ T2) (h2 : T2 ≤ π/3) :
    Φ a b c d T1 ≤ Φ a b c d T2 := by
  have := grow (f := fun u => Φ a b c d (T1+u) - Φ a b c d T1)
    (f' := fun u => a*(sinc (3*(T1+u))*3) + b*(sinc (9*(T1+u))*9) + c*(sinc (15*(T1+u))*15) + d*(sinc (21*(T1+u))*21)) (sub_nonneg.2 h) ?_ (by simp) ?_
  · rw [show T1 + (T2-T1) = T2 by ring] at this; linarith
  · intro u _ _
    have k : ∀ q : ℝ, HasDerivAt (fun u => Si (q*(T1+u))) (sinc (q*(T1+u))*q) u := by
      intro q
      have a1 : HasDerivAt (fun u => q*(T1+u)) q u := by simpa using ((hasDerivAt_id u).const_add T1).const_mul q
      exact (Si_deriv (q*(T1+u))).comp u a1
    exact ((((k 3).const_mul a).add ((k 9).const_mul b)).add ((k 15).const_mul c)).add ((k 21).const_mul d) |>.sub_const _
  · intro u u0 u1
    show 0 ≤ a*(sinc (3*(T1+u))*3) + b*(sinc (9*(T1+u))*9) + c*(sinc (15*(T1+u))*15) + d*(sinc (21*(T1+u))*21)
    have hT : 0 ≤ T1+u := by linarith
    have hT2 : T1+u ≤ π/3 := by linarith
    generalize T1+u = T at hT hT2
    have a0 : 0 ≤ a := by linarith
    rcases hT.eq_or_lt with rfl | hT
    · simp; positivity
    have r : ∀ q : ℝ, 0 < q → sinc (q*T)*q = sin (q*T)/T := fun q hq => by
      rw [sinc_of_ne_zero (by positivity)]; field_simp
    rw [r 3 (by norm_num), r 9 (by norm_num), r 15 (by norm_num), r 21 (by norm_num)]
    have s0 : 0 ≤ sin (3*T) := sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
    have b1 := abs_sin_nat 3 (3*T); have b2 := abs_sin_nat 5 (3*T); have b3 := abs_sin_nat 7 (3*T)
    rw [abs_of_nonneg s0] at b1 b2 b3
    rw [show ((3:ℕ):ℝ)*(3*T) = 9*T by push_cast; ring] at b1
    rw [show ((5:ℕ):ℝ)*(3*T) = 15*T by push_cast; ring] at b2
    rw [show ((7:ℕ):ℝ)*(3*T) = 21*T by push_cast; ring] at b3
    have c1 := mul_le_mul_of_nonneg_left (abs_le.1 b1).1 hb
    have c2 := mul_le_mul_of_nonneg_left (abs_le.1 b2).1 hc
    have c3 := mul_le_mul_of_nonneg_left (abs_le.1 b3).1 hd
    have c4 := mul_le_mul_of_nonneg_right ha s0
    push_cast at c1 c2 c3
    have : 0 ≤ (a*sin (3*T) + b*sin (9*T) + c*sin (15*T) + d*sin (21*T))/T := div_nonneg (by linarith) hT.le
    calc (0:ℝ) ≤ _ := this
      _ = _ := by ring
theorem Si_at {j : ℕ} {z c : ℚ} (hz : (z:ℝ) ≤ j*π) (hz2 : j*π ≤ z + 1/10000000) (h : Si z ≤ c) : Si (j*π) ≤ c + 1/10000000 := by
  have := Si_lip hz; linarith
theorem cos_odd {j : ℕ} (h : Odd j) : cos (j*π) = -1 := by rw [Real.cos_nat_mul_pi, h.neg_one_pow]
theorem Si1 : Si (((1:ℕ):ℝ)*π) ≤ 18519372/10000000 := by
  have := Si_at (j := 1) (z := 314159265/100000000) (by push_cast; linarith [pi_gt_d20]) (by push_cast; linarith [pi_lt_d20]) (Si_num (by norm_num) (by decide) k1)
  push_cast at this ⊢; linarith
theorem Si3 : Si (((3:ℕ):ℝ)*π) ≤ 16747619/10000000 := by
  have := Si_at (j := 3) (z := 942477795/100000000) (by push_cast; linarith [pi_gt_d20]) (by push_cast; linarith [pi_lt_d20]) (Si_num (by norm_num) (by decide) k3)
  push_cast at this ⊢; linarith
theorem Si5 : Si (((5:ℕ):ℝ)*π) ≤ 16339650/10000000 := by
  have := Si_at (j := 5) (z := 1570796325/100000000) (by push_cast; linarith [pi_gt_d20]) (by push_cast; linarith [pi_lt_d20]) (Si_num (by norm_num) (by decide) k5)
  push_cast at this ⊢; linarith
theorem Si7 : Si (((7:ℕ):ℝ)*π) ≤ 16160857/10000000 := by
  have := Si_at (j := 7) (z := 2199114855/100000000) (by push_cast; linarith [pi_gt_d20]) (by push_cast; linarith [pi_lt_d20]) (Si_num (by norm_num) (by decide) k7)
  push_cast at this ⊢; linarith
noncomputable def P1 (a b c d : ℝ) : ℝ := (18519372*a + 16747619*b + 16339650*c + 16160857*d)/10000000
noncomputable def P0 (a b c d : ℝ) : ℝ := (15376*a + 14590*b + 16740*c + 15001*d)/10000
theorem Φ_all {a b c d T : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (ha : 3*b+5*c+7*d ≤ a) (h0 : 0 ≤ T) : Φ a b c d T ≤ P1 a b c d := by
  have hp := pi_pos
  have a0 : 0 ≤ a := by linarith
  have main : ∀ T, π/3 ≤ T → Φ a b c d T ≤ P1 a b c d := by
    intro T h
    have k : ∀ (j : ℕ), Odd j → 0 < j → ∀ z, (j:ℝ)*π ≤ z → Si z ≤ Si (j*π) := fun j hj hp0 z hz =>
      Si_after (by have : (0:ℝ) < j := by exact_mod_cast hp0
                   positivity) hz (cos_odd hj)
    have e1 := (k 1 (by decide) (by norm_num) (3*T) (by push_cast; linarith)).trans Si1
    have e2 := (k 3 (by decide) (by norm_num) (9*T) (by push_cast; linarith)).trans Si3
    have e3 := (k 5 (by decide) (by norm_num) (15*T) (by push_cast; linarith)).trans Si5
    have e4 := (k 7 (by decide) (by norm_num) (21*T) (by push_cast; linarith)).trans Si7
    unfold Φ P1
    have := mul_le_mul_of_nonneg_left e1 a0; have := mul_le_mul_of_nonneg_left e2 hb
    have := mul_le_mul_of_nonneg_left e3 hc; have := mul_le_mul_of_nonneg_left e4 hd
    linarith
  rcases le_total T (π/3) with h | h
  · exact (Φ_mono hb hc hd ha h0 h le_rfl).trans (main _ le_rfl)
  · exact main T h
theorem Φ_low {a b c d T : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (ha : 3*b+5*c+7*d ≤ a) (h0 : 0 ≤ T) (h : T ≤ 62/100) : Φ a b c d T ≤ P0 a b c d := by
  have a0 : 0 ≤ a := by linarith
  refine (Φ_mono hb hc hd ha h0 h (by linarith [pi_gt_three])).trans ?_
  have e1 := Si_num (by norm_num) (by decide) z1; have e2 := Si_num (by norm_num) (by decide) z3
  have e3 := Si_num (by norm_num) (by decide) z5; have e4 := Si_num (by norm_num) (by decide) z7
  push_cast at e1 e2 e3 e4
  unfold Φ P0
  norm_num at e1 e2 e3 e4 ⊢
  have := mul_le_mul_of_nonneg_left e1 a0; have := mul_le_mul_of_nonneg_left e2 hb
  have := mul_le_mul_of_nonneg_left e3 hc; have := mul_le_mul_of_nonneg_left e4 hd
  linarith
end SineSum.Fin
#print axioms SineSum.Fin.mod0
#print axioms SineSum.Fin.mod1
#print axioms SineSum.Fin.mod2
#print axioms SineSum.Fin.Φ_all
#print axioms SineSum.Fin.Φ_low
