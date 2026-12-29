import GrowDepth.G4
/-! Growing depth, part 5: near π. -/
open Real Finset
namespace GrowDepth
/-- 1/sin² - 1/v² rises on (0,0.9] -/
theorem q_mono {u v : ℝ} (h0 : 0 < u) (h : u ≤ v) (h1 : v ≤ 9/10) : (sin u^2)⁻¹ - (u^2)⁻¹ ≤ (sin v^2)⁻¹ - (v^2)⁻¹ := by
  have hp := pi_gt_three
  have sp : ∀ t : ℝ, 0 < t → t ≤ 9/10 → 0 < sin t := fun t a b => sin_pos_of_pos_of_lt_pi a (by linarith)
  have hd : ∀ t : ℝ, 0 < t → t ≤ 9/10 → HasDerivAt (fun t => (sin t^2)⁻¹ - (t^2)⁻¹)
      (-(2*sin t*cos t)/(sin t^2)^2 - (-(2*t))/(t^2)^2) t := by
    intro t a b
    have h1 := ((hasDerivAt_sin t).pow 2).inv (pow_pos (sp t a b) 2).ne'
    have h2 := ((hasDerivAt_id t).pow 2).inv (pow_pos a 2).ne'
    refine HasDerivAt.congr_deriv (h1.sub h2) ?_
    norm_num
  have M : MonotoneOn (fun t => (sin t^2)⁻¹ - (t^2)⁻¹) (Set.Ioc 0 (9/10)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
    · exact fun t ht => (hd t ht.1 ht.2).continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Ioc] at ht; exact (hd t ht.1 ht.2.le).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Ioc] at ht
      rw [(hd t ht.1 ht.2.le).deriv]
      have t0 := ht.1
      have s0 := sp t ht.1 ht.2.le
      have a := sin_ge_sub_cube t0.le
      have c := cos_le_one_sub_sq_div_two_add_pow_four t
      have t2 : t^2 ≤ 81/100 := by nlinarith [ht.2]
      have b : 0 ≤ t - t^3/6 := by nlinarith [mul_pos t0 t0]
      have k1 : (t - t^3/6)^3 ≤ sin t^3 := pow_le_pow_left₀ b a 3
      have k2 : t^3*(1 - t^2/2 + t^4/24) ≤ (t - t^3/6)^3 := by
        have : (t - t^3/6)^3 - t^3*(1 - t^2/2 + t^4/24) = t^3*((t^2)^2*(1/24 - t^2/216)) := by ring
        have : 0 ≤ t^3*((t^2)^2*(1/24 - t^2/216)) := by
          have : 0 ≤ 1/24 - t^2/216 := by linarith
          positivity
        linarith
      have k3 : t^3*cos t ≤ sin t^3 := (mul_le_mul_of_nonneg_left c (by positivity)).trans (k2.trans k1)
      have e : -(2*sin t*cos t)/(sin t^2)^2 - (-(2*t))/(t^2)^2 = 2*(sin t^3 - t^3*cos t)/(t^3*sin t^3) := by field_simp; ring
      rw [e]; exact div_nonneg (by linarith) (by positivity)
  exact M ⟨h0, h.trans h1⟩ ⟨h0.trans_le h, h1⟩ h
theorem f_inv_diff {k : ℕ} {u v : ℝ} (h0 : 0 < u) (h : u ≤ v) (h1 : v ≤ 9/10) :
    1/f k u^2 - 1/f k v^2 ≤ 1/u^2 - 1/v^2 := by
  have hp := pi_gt_three
  induction k with
  | zero => simp
  | succ k ih =>
    rw [f_succ, f_succ]
    have := q_mono (f_pos (k := k) h0 (by linarith)) (f_mono (k := k) h0.le h (by linarith)) ((f_le_self (k := k) (h0.le.trans h) (by linarith)).trans h1)
    simp only [one_div] at ih ⊢; linarith
theorem f_inv_ge {k : ℕ} {z : ℝ} (h0 : 0 < z) (h1 : z ≤ 1) : 1/z^2 + k/3 ≤ 1/f k z^2 := by
  have hp := pi_gt_three
  induction k with
  | zero => simp
  | succ k ih =>
    have p := f_pos (k := k) h0 (by linarith)
    have a := sin_up p.le ((f_le_self h0.le (by linarith)).trans h1)
    have s := f_pos (k := k+1) h0 (by linarith)
    rw [f_succ] at s ⊢
    have : 1/f k z^2 + 1/3 ≤ 1/sin (f k z)^2 := by
      have e : 1/f k z^2 + 1/3 = (1+f k z^2/3)/f k z^2 := by field_simp
      rw [e, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    push_cast; linarith
/-- the weight -/
noncomputable def R (y : ℝ) (K : ℕ) : ℝ := 1/√(1 + 43/100*K^3*y^2)
theorem R_pos {y K} : 0 < R y K := by unfold R; positivity
theorem R_inv {y : ℝ} {K : ℕ} : 1/R y K^2 = 1 + 43/100*K^3*y^2 := by
  unfold R; rw [div_pow, one_pow, sq_sqrt (by positivity)]; simp
theorem num {p p' r r' θ : ℝ} (hp : 0 < p) (hp' : 0 < p') (hr : 0 < r) (hr' : 0 < r') (hθ : 0 ≤ θ)
    (h1 : 1/p'^2 ≤ 1/r^2) (h2 : 1/r^2 ≤ 1/r'^2) (h3 : θ*(1/r'^2 - 1/r^2) ≤ 1/p'^2 - 1/p^2) : θ*(r-r') ≤ p-p' := by
  have a1 : r ≤ p' := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at h1; exact sqle (by linarith) hp'.le
  have a2 : r' ≤ r := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at h2; exact sqle (by linarith) hr.le
  have I0 : 0 ≤ 1/p'^2 - 1/p^2 := le_trans (mul_nonneg hθ (by linarith)) h3
  have a3 : p' ≤ p := by
    have : 1/p^2 ≤ 1/p'^2 := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at this; exact sqle (by linarith) hp.le
  -- p-p' = I p²p'²/(p+p') ≥ I p'³/2 ≥ I r³/2
  have b1 : p-p' = (1/p'^2 - 1/p^2)*(p^2*p'^2/(p+p')) := by field_simp; ring
  have b2 : r^3/2 ≤ p^2*p'^2/(p+p') := by
    have c1 : p'^3/2 ≤ p^2*p'^2/(p+p') := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have : p'*(p+p') ≤ 2*p^2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg p')]
    have c2 : r^3 ≤ p'^3 := pow_le_pow_left₀ hr.le a1 3
    linarith
  have b3 : r-r' = (1/r'^2 - 1/r^2)*(r^2*r'^2/(r+r')) := by field_simp; ring
  have b4 : r^2*r'^2/(r+r') ≤ r^3/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 2*r'^2 ≤ r*(r+r') := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg r)]
  have J0 : 0 ≤ 1/r'^2 - 1/r^2 := by linarith
  calc θ*(r-r') = θ*(1/r'^2 - 1/r^2)*(r^2*r'^2/(r+r')) := by rw [b3]; ring
    _ ≤ θ*(1/r'^2 - 1/r^2)*(r^3/2) := by gcongr
    _ ≤ (1/p'^2 - 1/p^2)*(r^3/2) := by gcongr
    _ ≤ (1/p'^2 - 1/p^2)*(p^2*p'^2/(p+p')) := by gcongr
    _ = _ := b1.symm
/-- one pair of terms -/
theorem pair {k : ℕ} (hk : 11 ≤ k) {y : ℝ} (hy : 0 < y) (h : ((k+1:ℕ):ℝ)*y ≤ 9/10) :
    3/10*y*(R y (k+1) - R y (k+3)) ≤ f k (k*y)/k - f (k+1) (((k+1:ℕ):ℝ)*y)/((k+1:ℕ):ℝ) := by
  have hp := pi_gt_three
  have K0 : (11:ℝ) ≤ k := by exact_mod_cast hk
  have k0 : (0:ℝ) < k := by linarith
  have hc : ((k+1:ℕ):ℝ) = k+1 := by push_cast; ring
  rw [hc] at h ⊢
  set z := (k:ℝ)*y with hz
  set z' := ((k:ℝ)+1)*y with hz'
  have z0 : 0 < z := by positivity
  have zz : z ≤ z' := by rw [hz, hz']; nlinarith
  have z0' : 0 < z' := z0.trans_le zz
  have F0 := f_pos (k := k) z0 (by linarith)
  have F0' := f_pos (k := k+1) z0' (by linarith)
  have G0 := f_pos (k := k) z0' (by linarith)
  -- facts
  have a1 := f_inv_diff (k := k) z0 zz h
  have a2 := f_inv_ge (k := k) z0 (by linarith)
  have a3 : 1/f k z'^2 + 1/3 ≤ 1/f (k+1) z'^2 := by
    have a := sin_up G0.le ((f_le_self z0'.le (by linarith)).trans (by linarith))
    have s := F0'
    rw [f_succ] at s ⊢
    have e : 1/f k z'^2 + 1/3 = (1+f k z'^2/3)/f k z'^2 := by field_simp
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have a4 := f_inv_le (Q := 43/100) (B := 9/10) (by norm_num) (fun v a b => low43 a b) (k := k+1) z0' h
  have p1 : 1/(f k z/z)^2 = z^2*(1/f k z^2) := by field_simp
  have p2 : 1/(f (k+1) z'/z')^2 = z'^2*(1/f (k+1) z'^2) := by field_simp
  have r1 : 1/R y (k+1)^2 = 1 + 43/100*((k:ℝ)+1)^3*y^2 := by rw [R_inv]; push_cast; ring
  have r2 : 1/R y (k+3)^2 = 1 + 43/100*((k:ℝ)+3)^3*y^2 := by rw [R_inv]; push_cast; ring
  have key := num (p := f k z/z) (p' := f (k+1) z'/z') (r := R y (k+1)) (r' := R y (k+3)) (θ := 3/10)
    (by positivity) (by positivity) R_pos R_pos (by norm_num) ?_ ?_ ?_
  · have e1 : f k z/k = y*(f k z/z) := by rw [hz]; field_simp
    have e2 : f (k+1) z'/((k:ℝ)+1) = y*(f (k+1) z'/z') := by rw [hz']; field_simp
    rw [e1, e2]
    calc _ = y*(3/10*(R y (k+1) - R y (k+3))) := by ring
      _ ≤ y*(f k z/z - f (k+1) z'/z') := by gcongr
      _ = _ := by ring
  · rw [p2, r1]
    calc z'^2*(1/f (k+1) z'^2) ≤ z'^2*(1/z'^2 + 43/100*((k+1:ℕ):ℝ)) := by gcongr
      _ = 1 + 43/100*(z'^2*((k:ℝ)+1)) := by rw [hc]; field_simp
      _ = _ := by rw [hz']; ring
  · rw [r1, r2]; gcongr; linarith
  · rw [p1, p2, r1, r2]
    have b1 : 1/f k z^2 - 1/z^2 + 1/z'^2 + 1/3 ≤ 1/f (k+1) z'^2 := by linarith
    have b2 : z'^2*(1/f k z^2 - 1/z^2 + 1/z'^2 + 1/3) ≤ z'^2*(1/f (k+1) z'^2) := by gcongr
    have b3 : (z'^2 - z^2)*(k/3) ≤ (z'^2 - z^2)*(1/f k z^2 - 1/z^2) := by
      apply mul_le_mul_of_nonneg_left (by linarith); nlinarith
    have b4 : z^2*(1/z^2) = 1 := by field_simp
    have b5 : z'^2*(1/z'^2) = 1 := by field_simp
    have b6 : (z'^2 - z^2)*(k/3) + z'^2/3 ≤ z'^2*(1/f (k+1) z'^2) - z^2*(1/f k z^2) := by nlinarith
    refine le_trans ?_ b6
    have e : (z'^2 - z^2)*(k/3) + z'^2/3 = (3*(k:ℝ)^2+3*k+1)/3*y^2 := by rw [hz, hz']; ring
    rw [e]
    have : 3/10*(43/100*((k:ℝ)+3)^3 - 43/100*((k:ℝ)+1)^3) ≤ (3*(k:ℝ)^2+3*k+1)/3 := by nlinarith
    calc _ = 3/10*(43/100*((k:ℝ)+3)^3 - 43/100*((k:ℝ)+1)^3)*y^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this (sq_nonneg y)
theorem pairs {y : ℝ} (hy : 0 < y) : ∀ J : ℕ, 5 ≤ J → ((2*J:ℕ):ℝ)*y ≤ 9/10 → 3/10*y*(R y 12 - R y (2*J+2)) ≤ A (2*J) y := by
  intro J hJ
  have hp := pi_gt_three
  induction J, hJ using Nat.le_induction with
  | base => intro h; simp only [Nat.reduceMul, Nat.reduceAdd, sub_self, mul_zero]
            have h10 : ((10:ℕ):ℝ)*y ≤ 9/10 := by norm_num at h ⊢; linarith
            have := A_ge (p := 0) (by decide) hy 10 10 (by omega) (by omega) (h10.trans (by linarith))
            simpa [A] using this
  | succ J hJ ih =>
    intro h
    have h' : ((2*J+1+1:ℕ):ℝ)*y ≤ 9/10 := by convert h using 2
    have i := ih (le_trans (by gcongr; omega) h)
    have p := pair (k := 2*J+1) (by omega) hy h'
    rw [show 2*(J+1) = 2*J+1+1 by ring, A_succ, A_succ]
    have e : (-1:ℝ)^(2*J+2) = 1 := (show Even (2*J+2) from ⟨J+1, by ring⟩).neg_one_pow
    rw [e, show (-1:ℝ)^(2*J+1+2) = -1 by rw [show 2*J+1+2 = 2*J+2+1 by ring, pow_succ, e]; ring]
    rw [show 2*J+1+1 = 2*J+2 by ring] at p ⊢
    rw [show 2*J+1+3 = 2*J+2+2 by ring] at p
    linarith
/-- **Near π.** -/
theorem near_pi {y : ℝ} (hy : 0 < y) (hy' : y ≤ 1/50) {n : ℕ} (hn : 1 ≤ n) : 0 < A n y := by
  have hp := pi_gt_d2
  rcases le_or_gt (n*y) π with g | g
  · exact A_first hn hy (by linarith) g
  set J := ⌊9/20/y⌋₊
  have J1 : (J:ℝ)*y ≤ 9/20 := by have := Nat.floor_le (by positivity : 0 ≤ 9/20/y); rwa [le_div_iff₀ hy] at this
  have J2 : 9/20 < ((J:ℝ)+1)*y := by have := Nat.lt_floor_add_one (9/20/y); rwa [div_lt_iff₀ hy] at this
  have J5 : 5 ≤ J := by apply Nat.le_floor; rw [le_div_iff₀ hy]; push_cast; linarith
  have c2 : ((2*J:ℕ):ℝ)*y ≤ 9/10 := by push_cast; linarith
  have Jn : 2*J ≤ n := by
    have : ((2*J:ℕ):ℝ) ≤ n := le_of_mul_le_mul_right (by linarith) hy
    exact_mod_cast this
  have a := pairs hy J J5 c2
  have b := A_tail_first (p := 2*J) ⟨J, by ring⟩ hy (by linarith) Jn
  have r1 : 877/1000 ≤ R y 12 := by
    refine sqle ?_ R_pos.le
    have := R_inv (y := y) (K := 12)
    rw [div_eq_iff (by have := R_pos (y := y) (K := 12); positivity)] at this
    have y2 : y^2 ≤ 1/2500 := by nlinarith
    push_cast at this
    nlinarith [sq_nonneg (R y 12)]
  have r2 : R y (2*J+2) ≤ 246/1000 := by
    refine sqle ?_ (by norm_num)
    have := R_inv (y := y) (K := 2*J+2)
    rw [div_eq_iff (by have := R_pos (y := y) (K := 2*J+2); positivity)] at this
    set K : ℝ := ((2*J+2:ℕ):ℝ) with hK
    have k1 : 9/10 ≤ K*y := by rw [hK]; push_cast; linarith
    have k2 : (9/10:ℝ)^3 ≤ (K*y)^3 := pow_le_pow_left₀ (by norm_num) k1 3
    have k3 : 50*(9/10:ℝ)^3 ≤ K^3*y^2 := by
      have e : (K*y)^3 = K^3*y^2*y := by ring
      have : 0 ≤ K^3*y^2 := by rw [hK]; positivity
      rw [e] at k2; nlinarith
    nlinarith [sq_nonneg (R y (2*J+2))]
  have w : √3 * √(y/π)^3 * (7/2) ≤ 155/1000*y := by
    have q0 : 0 ≤ y/π := by positivity
    have q1 : y/π ≤ y/(314/100) := by gcongr; linarith
    have s1 : √(y/π) ≤ 8/100 := by rw [sqrt_le_left (by norm_num)]; norm_num; linarith
    have s3 : √3 ≤ 17321/10000 := by rw [sqrt_le_left (by norm_num)]; norm_num
    have e : √(y/π)^3 = (y/π)*√(y/π) := by rw [pow_succ, sq_sqrt q0]
    rw [e]
    calc √3*((y/π)*√(y/π))*(7/2) ≤ 17321/10000*((y/(314/100))*(8/100))*(7/2) := by gcongr
      _ ≤ _ := by nlinarith
  nlinarith
end GrowDepth
#print axioms GrowDepth.near_pi
