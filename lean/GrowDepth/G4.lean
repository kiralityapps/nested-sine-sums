import GrowDepth.G3
/-! Growing depth, part 4: the two ends. -/
open Real Finset
namespace GrowDepth
theorem f_pos {k : ℕ} {z : ℝ} (h0 : 0 < z) (h1 : z < π) : 0 < f k z := by
  induction k with
  | zero => exact h0
  | succ k ih =>
    rw [f_succ]; refine sin_pos_of_pos_of_lt_pi ih ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact h1
    · linarith [(abs_le.1 (f_abs_le_one hk z)).2, pi_gt_three]
theorem f_le_self {k : ℕ} {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ π) : f k z ≤ z := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (f_succ_le h0 h1).trans ih
/-- lower bound for the k-fold sine from one for the sine -/
theorem f_inv_le {Q B : ℝ} (hB : B ≤ 3) (hQ : ∀ v, 0 < v → v ≤ B → 1/sin v^2 ≤ 1/v^2 + Q) {k : ℕ} {z : ℝ} (h0 : 0 < z) (h1 : z ≤ B) :
    1/f k z^2 ≤ 1/z^2 + Q*k := by
  have hp := pi_gt_three
  induction k with
  | zero => simp
  | succ k ih =>
    rw [f_succ]; have := hQ (f k z) (f_pos h0 (by linarith)) ((f_le_self h0.le (by linarith)).trans h1)
    push_cast; linarith
theorem sin_low {v Q : ℝ} (h0 : 0 < v) (h2 : v^2 ≤ 2) (hQ : 0 ≤ Q) (h : 0 ≤ (Q - 1/3) + (1/36 - Q/3)*v^2 + Q/36*(v^2)^2) : 1/sin v^2 ≤ 1/v^2 + Q := by
  have a := sin_ge_sub_cube h0.le
  have b : 0 < v - v^3/6 := by nlinarith [mul_pos h0 h0]
  have c : (v - v^3/6)^2 ≤ sin v^2 := pow_le_pow_left₀ b.le a 2
  have d : v^2 ≤ (v - v^3/6)^2 * (1 + Q*v^2) := by
    have : (v - v^3/6)^2 * (1 + Q*v^2) - v^2 = (v^2)^2 * ((Q - 1/3) + (1/36 - Q/3)*v^2 + Q/36*(v^2)^2) := by ring
    have : 0 ≤ (v^2)^2 * ((Q - 1/3) + (1/36 - Q/3)*v^2 + Q/36*(v^2)^2) := by positivity
    linarith
  have s0 : 0 < sin v^2 := (pow_pos b 2).trans_le c
  have e : 1/v^2 + Q = (1+Q*v^2)/v^2 := by field_simp
  rw [e, div_le_div_iff₀ s0 (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ 1+Q*v^2)]
theorem low51 {v : ℝ} (h0 : 0 < v) (h1 : v ≤ 6/5) : 1/sin v^2 ≤ 1/v^2 + 51/100 := by
  have t : v^2 ≤ 36/25 := by nlinarith
  exact sin_low h0 (by linarith) (by norm_num) (by nlinarith [sq_nonneg v])
theorem low43 {v : ℝ} (h0 : 0 < v) (h1 : v ≤ 9/10) : 1/sin v^2 ≤ 1/v^2 + 43/100 := by
  have t : v^2 ≤ 81/100 := by nlinarith
  exact sin_low h0 (by linarith) (by norm_num) (by nlinarith [sq_nonneg v])
/-! ### near 0 -/
theorem sqle {a b : ℝ} (h : a^2 ≤ b^2) (hb : 0 ≤ b) : a ≤ b := (abs_le_of_sq_le_sq' h hb).2
noncomputable def H (v : ℝ) : ℝ := 13/5*v/(v+13/5)
theorem S_low {ξ : ℝ} (hξ : 0 < ξ) (L : ℕ) (hL : L*ξ^3 ≤ 6/5) : ξ*(H (((L+1:ℕ):ℝ)*ξ^2) - H (ξ^2)) ≤ S L (ξ^3) := by
  induction L with
  | zero => simp [S]
  | succ L ih =>
    have x0 : 0 < ξ^3 := by positivity
    have hL' : (L:ℝ)*ξ^3 ≤ 6/5 := le_trans (by push_cast; nlinarith) hL
    have := ih hL'
    rw [S_succ]
    set k : ℝ := ((L+1:ℕ):ℝ) with hk
    have k0 : 0 < k := by rw [hk]; positivity
    set v := k*ξ^2 with hv
    have v0 : 0 < v := by positivity
    have z0 : 0 < k*ξ^3 := by positivity
    have e2 : ((L+1+1:ℕ):ℝ)*ξ^2 = v + ξ^2 := by rw [hv, hk]; push_cast; ring
    have F := f_inv_le (Q := 51/100) (B := 6/5) (by norm_num) (fun v a b => low51 a b) (k := L+1) z0 hL
    set F0 := f (L+1) (k*ξ^3) with hF
    have F1 : 0 < F0 := f_pos z0 (by linarith [pi_gt_three])
    -- F0 ≥ z b²/(v+b)²
    have F2 : (k*ξ^3)^2 ≤ F0^2 * (1 + 51/100*v^3) := by
      have : 1/F0^2 ≤ (1 + 51/100*v^3)/(k*ξ^3)^2 := by
        refine F.trans (le_of_eq ?_); rw [← hk, hv]; field_simp
      rw [div_le_div_iff₀ (by positivity) (by positivity)] at this; linarith
    have poly : (1 + 51/100*v^3)*(13/5)^4 ≤ (v+13/5)^4 := by
      have : 0 ≤ v^3 + (52/5 - 51/100*(13/5)^4)*v^2 + 6*(13/5)^2*v + 4*(13/5)^3 := by
        rcases le_total v 13 with c | c
        · nlinarith [mul_nonneg v0.le (sq_nonneg (v - 32/5)), mul_nonneg v0.le (sub_nonneg.2 c)]
        · nlinarith [mul_nonneg (mul_nonneg v0.le v0.le) (sub_nonneg.2 c)]
      nlinarith [mul_nonneg v0.le this]
    have F3 : k*ξ^3 * (13/5)^2 ≤ F0 * (v+13/5)^2 := by
      refine sqle ?_ (by positivity)
      calc (k*ξ^3 * (13/5)^2)^2 = (k*ξ^3)^2 * (13/5)^4 := by ring
        _ ≤ F0^2 * (1 + 51/100*v^3) * (13/5)^4 := by gcongr
        _ = F0^2 * ((1 + 51/100*v^3) * (13/5)^4) := by ring
        _ ≤ F0^2 * (v+13/5)^4 := by gcongr
        _ = _ := by ring
    have F4 : ξ*(H (v+ξ^2) - H v) ≤ F0/k := by
      have e : ξ*(H (v+ξ^2) - H v) = ξ^3*(13/5)^2/((v+13/5)*(v+ξ^2+13/5)) := by unfold H; field_simp; ring
      rw [e, div_le_div_iff₀ (by positivity) k0]
      calc ξ^3*(13/5)^2*k = k*ξ^3*(13/5)^2 := by ring
        _ ≤ F0*(v+13/5)^2 := F3
        _ ≤ F0*((v+13/5)*(v+ξ^2+13/5)) := by gcongr; nlinarith [sq_nonneg ξ]
    rw [e2]; linarith
/-- **Near 0.** -/
theorem near_zero {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/20) {n : ℕ} (hn : 1 ≤ n) : 0 < S n x := by
  have hp := pi_gt_d2
  have hp' := pi_lt_d2
  rcases le_or_gt (n*x) π with g | g
  · exact S_first hn hx (by linarith) g
  obtain ⟨ξ, hξ, rfl⟩ : ∃ ξ : ℝ, 0 < ξ ∧ ξ^3 = x := ⟨x^((1:ℝ)/3), by positivity, by rw [← rpow_natCast, ← rpow_mul hx.le]; norm_num⟩
  have hξ1 : ξ ≤ 369/1000 := by
    by_contra h; push Not at h
    have : (369/1000:ℝ)^3 < ξ^3 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
    norm_num at this; linarith
  set L := ⌊6/5/ξ^3⌋₊
  set K := ⌊π/ξ^3⌋₊
  have L1 : (L:ℝ)*ξ^3 ≤ 6/5 := by have := Nat.floor_le (by positivity : 0 ≤ 6/5/ξ^3); rwa [le_div_iff₀ hx] at this
  have L2 : 6/5 < ((L+1:ℕ):ℝ)*ξ^3 := by have := Nat.lt_floor_add_one (6/5/ξ^3); rw [div_lt_iff₀ hx] at this; exact_mod_cast this
  have K1 : (K:ℝ)*ξ^3 ≤ π := by have := Nat.floor_le (by positivity : 0 ≤ π/ξ^3); rwa [le_div_iff₀ hx] at this
  have K2 : π < ((K+1:ℕ):ℝ)*ξ^3 := by have := Nat.lt_floor_add_one (π/ξ^3); rw [div_lt_iff₀ hx] at this; exact_mod_cast this
  have LK : L ≤ K := Nat.floor_le_floor (by gcongr; linarith)
  have Kn : K ≤ n := by
    have : (K:ℝ) ≤ n := le_of_mul_le_mul_right (K1.trans g.le) hx
    exact_mod_cast this
  have K3 : 309/100 < K*ξ^3 := by push_cast at K2; linarith
  have K0 : (0:ℝ) < K := by by_contra h; push Not at h; nlinarith
  have K0' : 1 ≤ K := by exact_mod_cast K0
  have a := S_low hξ L L1
  have b := S_mono_first LK hx.le K1
  have c := S_tail K0' Kn (ξ^3)
  -- H at the end
  have h1 : 13/10 ≤ H (((L+1:ℕ):ℝ)*ξ^2) - H (ξ^2) := by
    set u := ((L+1:ℕ):ℝ)*ξ^2 with hu
    have u1 : 6/5 < u*ξ := by rw [hu]; linarith [show ((L+1:ℕ):ℝ)*ξ^2*ξ = ((L+1:ℕ):ℝ)*ξ^3 by ring]
    have u2 : 325/100 ≤ u := by by_contra h; push Not at h; nlinarith
    have s1 : ξ^2 ≤ 1362/10000 := by nlinarith
    have h2 : 1444/1000 ≤ H u := by unfold H; rw [le_div_iff₀ (by linarith)]; linarith
    have h3 : H (ξ^2) ≤ ξ^2 := by unfold H; rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (ξ^2)]
    linarith
  have h2 : 2*√3/√K < 13/10*ξ := by
    rw [div_lt_iff₀ (sqrt_pos.2 K0)]
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow, mul_pow, mul_pow, sq_sqrt K0.le, sq_sqrt (by norm_num)]
    have : ξ*(ξ^2*K) ≤ 369/1000*(ξ^2*K) := by gcongr
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h1 hξ.le]
end GrowDepth
#print axioms GrowDepth.near_zero
