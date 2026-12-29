import GrowDepth.G1
/-! Growing depth, part 2: alternating sums over arches. -/
open Real Finset
namespace GrowDepth
theorem f_sign {k m : ℕ} (hk : 1 ≤ k) (z : ℝ) : f k (z + m*π) = (-1)^m * f k z := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
  have h : ∀ w, f (j+1) w = f j (sin w) := fun w => Function.iterate_succ_apply _ _ _
  rw [h, h, sin_add_nat_mul_pi]
  rcases neg_one_pow_eq_or ℝ m with e | e <;> rw [e]
  · simp
  · rw [neg_one_mul, f_neg, neg_one_mul]
/-- **One arch.** -/
theorem arch {y : ℝ} (hy : 0 < y) {m k0 n : ℕ} (hk0 : 1 ≤ k0) (h0 : m*π ≤ k0*y) (hn : k0 ≤ n) (h1 : n*y ≤ (m+1)*π) :
    |∑ k ∈ Icc k0 n, (-1)^k * (f k (k*y) / k)| ≤ √3 / √k0^3 := by
  have hp := pi_pos
  set z : ℕ → ℝ := fun k => k*y - m*π with hz
  set b : ℕ → ℝ := fun k => f k (z k) / k with hb
  set U : ℕ → ℝ := fun k => f k0 (min (z k) (π/2)) / k0 with hU
  have K0 : (0:ℝ) < k0 := by exact_mod_cast hk0
  have zmono : ∀ {i j : ℕ}, i ≤ j → z i ≤ z j := fun {i j} h => by
    have : (i:ℝ) ≤ j := by exact_mod_cast h
    simp only [hz]; nlinarith
  have z0 : ∀ {j : ℕ}, k0 ≤ j → 0 ≤ z j := fun {j} h => le_trans (by simp only [hz]; linarith) (zmono h)
  have z1 : ∀ {j : ℕ}, j ≤ n → z j ≤ π := fun {j} h => (zmono h).trans (by simp only [hz]; linarith)
  have key : ∀ j, k0 ≤ j → j ≤ n → ∃ P, ∑ k ∈ Icc k0 j, (-1)^k * (f k (k*y) / k) = (-1)^m * (-1)^j * P ∧ b j - U j ≤ P ∧ P ≤ U j := by
    intro j hj
    have hterm : ∀ k, 1 ≤ k → f k (k*y) / k = (-1)^m * b k := fun k hk => by
      have := f_sign (m := m) hk (z k)
      rw [show z k + m*π = k*y by simp only [hz]; ring] at this
      rw [this]; simp only [hb]; ring
    induction j, hj using Nat.le_induction with
    | base =>
      intro _
      refine ⟨b k0, ?_, ?_, ?_⟩
      · rw [Icc_self, sum_singleton, hterm k0 hk0]; ring
      · have : 0 ≤ U k0 := div_nonneg (f_nonneg (le_min (z0 le_rfl) (by linarith)) ((min_le_right _ _).trans (by linarith))) K0.le
        linarith
      · simp only [hb, hU]
        apply div_le_div_of_nonneg_right _ K0.le
        rcases le_total (z k0) (π/2) with c | c
        · rw [min_eq_left c]
        · rw [min_eq_right c]; exact f_anti hk0 le_rfl c (z1 (by omega))
    | succ j hj ih =>
      intro hjn
      obtain ⟨P, e, l, u⟩ := ih (by omega)
      have J0 : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
      have hzz := zmono (Nat.le_succ j)
      have a0 := z0 hj
      have a1 := z1 hjn
      have mm : min (z j) (π/2) ≤ min (z (j+1)) (π/2) := min_le_min_right _ hzz
      have m0 : 0 ≤ min (z j) (π/2) := le_min a0 (by linarith)
      have Umono : U j ≤ U (j+1) := div_le_div_of_nonneg_right (f_mono m0 mm (min_le_right _ _)) K0.le
      have b1 : b (j+1) ≤ f j (z (j+1)) / j := by
        simp only [hb]
        have q1 := f_succ_le (k := j) (a0.trans hzz) a1
        have q0 := f_nonneg (k := j) (a0.trans hzz) a1
        push_cast
        calc _ ≤ f j (z (j+1)) / ((j:ℝ)+1) := by gcongr
          _ ≤ _ := by gcongr; linarith
      have step : b (j+1) - b j ≤ U (j+1) - U j := by
        rcases le_total (z j) (π/2) with c | c
        · have r1 : f j (z (j+1)) ≤ f j (min (z (j+1)) (π/2)) := by
            rcases le_total (z (j+1)) (π/2) with d | d
            · rw [min_eq_left d]
            · rw [min_eq_right d]; exact f_anti (by omega) le_rfl d a1
          have r2 := f_rise (p := k0) (k := j) hj m0 mm (min_le_right _ _)
          have r3 := f_mono (k := k0) m0 mm (min_le_right _ _)
          have hjk : (k0:ℝ) ≤ j := by exact_mod_cast hj
          have e1 : b j = f j (min (z j) (π/2)) / j := by simp only [hb]; rw [min_eq_left c]
          calc b (j+1) - b j ≤ f j (min (z (j+1)) (π/2)) / j - f j (min (z j) (π/2)) / j := by
                rw [e1]; have := div_le_div_of_nonneg_right r1 J0.le; linarith
            _ = (f j (min (z (j+1)) (π/2)) - f j (min (z j) (π/2))) / j := by ring
            _ ≤ (f k0 (min (z (j+1)) (π/2)) - f k0 (min (z j) (π/2))) / j := by gcongr
            _ ≤ (f k0 (min (z (j+1)) (π/2)) - f k0 (min (z j) (π/2))) / k0 := by
                apply div_le_div_of_nonneg_left (by linarith) K0 hjk
            _ = _ := by simp only [hU]; ring
        · have r1 := div_le_div_of_nonneg_right (f_anti (k := j) (by omega) c hzz a1) J0.le
          have : b j = f j (z j) / j := rfl
          linarith
      refine ⟨b (j+1) - P, ?_, by linarith, by linarith⟩
      rw [sum_Icc_succ_top (by omega), e, hterm (j+1) (by omega)]; ring
  obtain ⟨P, e, l, u⟩ := key n hn le_rfl
  have bn : 0 ≤ b n := div_nonneg (f_nonneg (z0 hn) (z1 le_rfl)) (Nat.cast_nonneg n)
  rw [e, abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_pow, one_mul, one_mul]
  have s0 := sqrt_pos.2 K0
  have uu : U n ≤ √3 / √k0^3 := by
    have := (le_abs_self _).trans (f_abs_le hk0 (min (z n) (π/2)))
    simp only [hU]
    rw [div_le_iff₀ K0]
    refine this.trans (le_of_eq ?_)
    nth_rewrite 3 [← sq_sqrt K0.le]; field_simp
  exact (abs_le.2 ⟨by linarith, by linarith⟩).trans uu
/-- **All later arches.** -/
theorem arches {y : ℝ} (hy : 0 < y) {c : ℝ} : ∀ (d m k0 n : ℕ), 1 ≤ m → 1 ≤ k0 → m*π ≤ k0*y → n*y ≤ (m+d)*π → 2*m + 3/2 ≤ c*m →
    |∑ k ∈ Icc k0 n, (-1)^k * (f k (k*y) / k)| ≤ √3 * √(y/π)^3 * c / √m := by
  have hp := pi_pos
  have hq : 0 < √(y/π) := sqrt_pos.2 (by positivity)
  -- one arch, in terms of m
  have one : ∀ {m k0 : ℕ}, 1 ≤ m → 1 ≤ k0 → m*π ≤ k0*y → √3 / √k0^3 ≤ √3 * √(y/π)^3 / √m^3 := by
    intro m k0 hm hk h
    have M0 : (0:ℝ) < m := by exact_mod_cast hm
    have K0 : (0:ℝ) < k0 := by exact_mod_cast hk
    have : √m ≤ √(y/π) * √k0 := by
      rw [← sqrt_mul (by positivity)]; apply sqrt_le_sqrt
      rw [div_mul_eq_mul_div, le_div_iff₀ hp]; linarith
    have h3 : √m^3 ≤ √(y/π)^3 * √k0^3 := by rw [← mul_pow]; exact pow_le_pow_left₀ (sqrt_nonneg _) this 3
    have := sqrt_pos.2 M0
    have := sqrt_pos.2 K0
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sqrt_nonneg (3:ℝ)]
  have cge : ∀ {m : ℕ}, 1 ≤ m → 2*(m:ℝ) + 3/2 ≤ c*m → 2 ≤ c := by
    intro m hm h
    have M0 : (0:ℝ) < m := by exact_mod_cast hm
    by_contra hc; push Not at hc; nlinarith
  have E0 : 0 ≤ √3 * √(y/π)^3 := by positivity
  have small : ∀ {m : ℕ}, 1 ≤ m → 2*(m:ℝ) + 3/2 ≤ c*m → √3 * √(y/π)^3 / √m^3 ≤ √3 * √(y/π)^3 * c / √m := by
    intro m hm h
    have M0 : (1:ℝ) ≤ m := by exact_mod_cast hm
    have s1 : 1 ≤ √m := by rw [show (1:ℝ) = √1 by simp]; exact sqrt_le_sqrt M0
    have c2 := cge hm h
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : √m ≤ c * √m^3 := by nlinarith [pow_le_pow_right₀ s1 (by norm_num : 1 ≤ 3), pow_nonneg (sqrt_nonneg (m:ℝ)) 3]
    nlinarith
  intro d
  induction d with
  | zero =>
    intro m k0 n hm hk h0 hn hc
    rcases Nat.lt_or_ge n k0 with h | h
    · rw [Icc_eq_empty (by omega), sum_empty, abs_zero]
      have := cge hm hc; positivity
    · push_cast at hn
      exact (arch hy hk h0 h (by linarith)).trans ((one hm hk h0).trans (small hm hc))
  | succ d ih =>
    intro m k0 n hm hk h0 hn hc
    rcases Nat.lt_or_ge n k0 with h | h
    · rw [Icc_eq_empty (by omega), sum_empty, abs_zero]
      have := cge hm hc; positivity
    rcases le_or_gt (n*y) ((m+1)*π) with g | g
    · exact (arch hy hk h0 h g).trans ((one hm hk h0).trans (small hm hc))
    have M0 : (1:ℝ) ≤ m := by exact_mod_cast hm
    have c2 := cge hm hc
    have hc' : 2*((m+1 : ℕ):ℝ) + 3/2 ≤ c*((m+1 : ℕ):ℝ) := by push_cast; nlinarith
    have hn' : (n:ℝ)*y ≤ (((m+1:ℕ):ℝ)+d)*π := by push_cast at hn ⊢; linarith
    have sm := sqrt_pos.2 (by linarith : (0:ℝ) < m)
    have smm : √(m:ℝ) ≤ √((m+1:ℕ):ℝ) := sqrt_le_sqrt (by push_cast; linarith)
    rcases le_or_gt (((m+1:ℕ):ℝ)*π) (k0*y) with g' | g'
    · refine (ih (m+1) k0 n (by omega) hk g' hn' hc').trans ?_
      gcongr
    · set k1 := ⌊((m:ℝ)+1)*π/y⌋₊ with hk1
      have t0 : (0:ℝ) ≤ ((m:ℝ)+1)*π/y := by positivity
      have f1 : (k1:ℝ)*y ≤ (m+1)*π := by have := Nat.floor_le t0; rwa [le_div_iff₀ hy] at this
      have f2 : ((m:ℝ)+1)*π < ((k1:ℝ)+1)*y := by have := Nat.lt_floor_add_one (((m:ℝ)+1)*π/y); rwa [div_lt_iff₀ hy] at this
      have k01 : k0 ≤ k1 := by
        apply Nat.le_floor; rw [le_div_iff₀ hy]; push_cast at g'; linarith
      have k1n : k1 ≤ n := by
        have : (k1:ℝ) ≤ n := le_of_mul_le_mul_right (f1.trans g.le) hy
        exact_mod_cast this
      have split : ∑ k ∈ Icc k0 n, (-1)^k * (f k (k*y) / k) = ∑ k ∈ Icc k0 k1, (-1)^k * (f k (k*y) / k) + ∑ k ∈ Icc (k1+1) n, (-1)^k * (f k (k*y) / k) := by
        rw [← sum_union]
        · congr 1; ext t; simp only [mem_union, mem_Icc]; omega
        · rw [disjoint_left]; intro t; simp only [mem_Icc]; omega
      rw [split]
      have A := (arch hy hk h0 k01 f1).trans (one hm hk h0)
      have B := ih (m+1) (k1+1) n (by omega) (by omega) (by push_cast; exact f2.le) hn' hc'
      refine (abs_add_le _ _).trans ((add_le_add A B).trans ?_)
      -- 1/√m³ + c/√(m+1) ≤ c/√m
      set p := √(m:ℝ) with hpdef
      set q := √((m+1:ℕ):ℝ) with hqdef
      have p2 : p^2 = m := sq_sqrt (by linarith)
      have q2 : q^2 = m+1 := by rw [hqdef, sq_sqrt (by positivity)]; push_cast; ring
      have q0 : 0 < q := sm.trans_le smm
      have pq : p*q ≤ m + 1/2 := by nlinarith [sq_nonneg (p-q)]
      have fin : 1/p^3 + c/q ≤ c/p := by
        have e1 : c/p - c/q = c/(p*q*(p+q)) := by
          field_simp; nlinarith
        have e2 : 1/p^3 ≤ c/(p*q*(p+q)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : q*(p+q) ≤ c*p^2 := by rw [p2]; nlinarith
          nlinarith
        linarith
      calc √3 * √(y/π)^3 / p^3 + √3 * √(y/π)^3 * c / q = (√3 * √(y/π)^3) * (1/p^3 + c/q) := by ring
        _ ≤ (√3 * √(y/π)^3) * (c/p) := by gcongr
        _ = _ := by ring
end GrowDepth
#print axioms GrowDepth.arches
