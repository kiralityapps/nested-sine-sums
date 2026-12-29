import GrowDepth.G2
/-! Growing depth, part 3: the sums, their tails, and the first positive stretch at each end. -/
open Real Finset
namespace GrowDepth
/-- the sum: term k is the k-fold sine of k x, over k -/
noncomputable def S (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ Icc 1 n, f k (k*x) / k
/-- the same sum seen from π -/
noncomputable def A (n : ℕ) (y : ℝ) : ℝ := ∑ k ∈ Icc 1 n, (-1)^(k+1) * (f k (k*y) / k)
theorem S_succ (n x) : S (n+1) x = S n x + f (n+1) (((n+1:ℕ):ℝ)*x) / ((n+1:ℕ):ℝ) := by unfold S; rw [sum_Icc_succ_top (by omega)]
theorem A_succ (n y) : A (n+1) y = A n y + (-1)^(n+2) * (f (n+1) (((n+1:ℕ):ℝ)*y) / ((n+1:ℕ):ℝ)) := by unfold A; rw [sum_Icc_succ_top (by omega)]
theorem S_split {N n : ℕ} (h : N ≤ n) (x) : S n x = S N x + ∑ k ∈ Icc (N+1) n, f k (k*x) / k := by
  unfold S; rw [← sum_union]
  · congr 1; ext t; simp only [mem_union, mem_Icc]; omega
  · rw [disjoint_left]; intro t; simp only [mem_Icc]; omega
theorem S_reflect (n : ℕ) (y : ℝ) : S n (π - y) = A n y := by
  refine sum_congr rfl fun k hk => ?_
  have h := f_sign (m := k) (mem_Icc.1 hk).1 (-(k*y))
  rw [show -(k*y) + k*π = k*(π-y) by ring, f_neg] at h
  rw [h]; ring
theorem A_split {N n : ℕ} (h : N ≤ n) (y) : A n y = A N y - ∑ k ∈ Icc (N+1) n, (-1)^k * (f k (k*y) / k) := by
  have : A n y = A N y + ∑ k ∈ Icc (N+1) n, (-1)^(k+1) * (f k (k*y) / k) := by
    unfold A; rw [← sum_union]
    · congr 1; ext t; simp only [mem_union, mem_Icc]; omega
    · rw [disjoint_left]; intro t; simp only [mem_Icc]; omega
  rw [this, sub_eq_add_neg, ← sum_neg_distrib]; congr 1
  exact sum_congr rfl fun k _ => by ring
/-- tail, any angle -/
theorem tail {N : ℕ} (hN : 1 ≤ N) (x : ℝ) : ∀ n, N ≤ n → |∑ k ∈ Icc (N+1) n, f k (k*x) / k| ≤ 2*√3*(1/√N - 1/√n) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Icc_succ_top (by omega)]
    refine (abs_add_le _ _).trans ?_
    have N0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have t := f_abs_le (k := n+1) (by omega) (((n+1:ℕ):ℝ)*x)
    set p := √(n:ℝ) with hp
    set q := √((n+1:ℕ):ℝ) with hq
    have p2 : p^2 = n := sq_sqrt N0.le
    have q2 : q^2 = ((n+1:ℕ):ℝ) := sq_sqrt (Nat.cast_nonneg _)
    have q2' : q^2 = p^2+1 := by rw [q2, p2]; push_cast; ring
    have p0 : 0 < p := sqrt_pos.2 N0
    have q0 : 0 < q := sqrt_pos.2 (by positivity)
    have pq : p ≤ q := by nlinarith
    clear_value p q
    have M0 : (0:ℝ) < ((n+1:ℕ):ℝ) := by positivity
    have term : |f (n+1) (((n+1:ℕ):ℝ)*x) / ((n+1:ℕ):ℝ)| ≤ √3 * (1/q^3) := by
      rw [abs_div, abs_of_pos M0]
      calc _ ≤ (√3/q)/((n+1:ℕ):ℝ) := div_le_div_of_nonneg_right t M0.le
        _ = (√3/q)/q^2 := by rw [q2]
        _ = _ := by field_simp
    have step : 1/q^3 ≤ 2*(1/p - 1/q) := by
      have d1 : (q-p)*(p+q) = 1 := by linarith [show (q-p)*(p+q) = q^2-p^2 by ring]
      have e : 2*(1/p - 1/q) = 2/(p*q*(p+q)) := by
        rw [eq_div_iff (by positivity)]
        have : 2*(1/p - 1/q)*(p*q*(p+q)) = 2*((q-p)*(p+q)) := by field_simp
        rw [this, d1]; norm_num
      have k1 : p*(p+q) ≤ 2*q^2 := by nlinarith only [pq, p0, q0]
      rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
      calc 1*(p*q*(p+q)) = q*(p*(p+q)) := by ring
        _ ≤ q*(2*q^2) := by gcongr
        _ = _ := by ring
    have s3 := sqrt_nonneg (3:ℝ)
    calc _ ≤ 2*√3*(1/√N - 1/p) + √3*(1/q^3) := add_le_add ih term
      _ ≤ 2*√3*(1/√N - 1/p) + √3*(2*(1/p - 1/q)) := by gcongr
      _ = _ := by ring
theorem S_tail {N n : ℕ} (hN : 1 ≤ N) (h : N ≤ n) (x) : S N x - 2*√3/√N ≤ S n x := by
  rw [S_split h]
  have a := (abs_le.1 (tail hN x n h)).1
  have b : 2*√3*(1/√N - 1/√n) ≤ 2*√3/√N := by
    have : 0 ≤ 2*√3*(1/√(n:ℝ)) := by positivity
    calc _ = 2*√3/√N - 2*√3*(1/√(n:ℝ)) := by ring
      _ ≤ _ := by linarith
  linarith
/-- below the first zero of the last term everything is positive -/
theorem S_mono_first {p n : ℕ} (hpn : p ≤ n) {x : ℝ} (hx : 0 ≤ x) (h : n*x ≤ π) : S p x ≤ S n x := by
  rw [S_split hpn]
  have : 0 ≤ ∑ k ∈ Icc (p+1) n, f k (k*x) / k := sum_nonneg fun k hk => by
    have : (k:ℝ) ≤ n := by exact_mod_cast (mem_Icc.1 hk).2
    exact div_nonneg (f_nonneg (by positivity) (by nlinarith)) (Nat.cast_nonneg k)
  linarith
theorem S_one (x) : S 1 x = sin x := by simp [S, f_one]
theorem S_first {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) (hx' : x < π) (h : n*x ≤ π) : 0 < S n x :=
  (by rw [S_one]; exact sin_pos_of_pos_of_lt_pi hx hx' : 0 < S 1 x).trans_le (S_mono_first hn hx.le h)
/-! from π -/
theorem a_nonneg {k : ℕ} {y : ℝ} (hy : 0 ≤ y) (h : k*y ≤ π) : 0 ≤ f k (k*y) / k := div_nonneg (f_nonneg (by positivity) h) (Nat.cast_nonneg k)
theorem a_anti {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : 0 < y) (h : ((k+1:ℕ):ℝ)*y ≤ π) : f (k+1) (((k+1:ℕ):ℝ)*y) / ((k+1:ℕ):ℝ) ≤ f k (k*y) / k := by
  have K0 : (0:ℝ) < k := by exact_mod_cast hk
  have le : (k:ℝ)*y ≤ ((k+1:ℕ):ℝ)*y := by push_cast; nlinarith
  have r := f_ratio (k := k) (by positivity : (0:ℝ) < k*y) le h
  have s := f_succ_le (k := k) (by positivity : (0:ℝ) ≤ ((k+1:ℕ):ℝ)*y) h
  rw [div_le_div_iff₀ (by positivity) K0]
  have r' : f k (((k+1:ℕ):ℝ)*y) * k ≤ f k (k*y) * ((k+1:ℕ):ℝ) := by
    refine le_of_mul_le_mul_right ?_ hy; linarith
  nlinarith
theorem A_ge {p : ℕ} (hp : Even p) {y : ℝ} (hy : 0 < y) : ∀ (d n : ℕ), n ≤ p + d → p ≤ n → n*y ≤ π → A p y ≤ A n y := by
  intro d
  induction d using Nat.strong_induction_on generalizing p with
  | _ d ih =>
    intro n h1 h2 h3
    rcases Nat.eq_or_lt_of_le h2 with rfl | h4
    · exact le_rfl
    have e1 : (-1:ℝ)^(p+2) = 1 := (hp.add (by decide)).neg_one_pow
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h4) with h5 | h5
    · have h5 : n = p+1 := h5.symm
      subst h5
      rw [A_succ, e1, one_mul]; linarith [a_nonneg hy.le h3]
    · have h6 : p+2 ≤ n := h5
      have hh : ((p+1+1:ℕ):ℝ)*y ≤ π := by
        have : ((p+2:ℕ):ℝ) ≤ n := by exact_mod_cast h6
        nlinarith
      have st : A p y ≤ A (p+2) y := by
        rw [show p+2 = (p+1)+1 by ring, A_succ, A_succ, e1, show (-1:ℝ)^(p+1+2) = -1 by rw [show p+1+2 = p+2+1 by ring, pow_succ, e1]; ring]
        have := a_anti (k := p+1) (by omega) hy hh
        linarith
      exact st.trans (ih (d-2) (by omega) (hp.add (by decide)) n (by omega) h6 h3)
theorem A_first {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hy : 0 < y) (hy' : y < π) (h : n*y ≤ π) : 0 < A n y := by
  have a1 : A 1 y = sin y := by simp [A, f_one]
  have s0 := sin_pos_of_pos_of_lt_pi hy hy'
  rcases Nat.eq_or_lt_of_le hn with rfl | h2
  · rw [a1]; exact s0
  have h2' : 2 ≤ n := h2
  refine lt_of_lt_of_le ?_ (A_ge (p := 2) (by decide) hy n n (by omega) h2' h)
  have h3 : 2*y ≤ π := by have : (2:ℝ) ≤ n := by exact_mod_cast h2'
                          nlinarith
  rw [show (2:ℕ) = 1+1 from rfl, A_succ, a1]
  have e : f (1+1) (((1+1:ℕ):ℝ)*y) = sin (sin (2*y)) := by rw [f_succ, f_one]; norm_num
  rw [e]
  have u0 : 0 ≤ sin (2*y) := sin_nonneg_of_nonneg_of_le_pi (by linarith) h3
  have u1 := sin_le u0
  have u2 : sin (2*y) = 2*sin y*cos y := sin_two_mul y
  have u3 : cos y < 1 := by
    rw [← cos_zero]; exact cos_lt_cos_of_nonneg_of_le_pi le_rfl hy'.le hy
  norm_num; nlinarith
/-- tail seen from π, general -/
theorem A_tail {N n m : ℕ} {c y : ℝ} (hy : 0 < y) (hm : 1 ≤ m) (h0 : m*π ≤ ((N+1:ℕ):ℝ)*y) (hc : 2*(m:ℝ) + 3/2 ≤ c*m) (h : N ≤ n) :
    A N y - √3 * √(y/π)^3 * c / √m ≤ A n y := by
  obtain ⟨d, hd⟩ := exists_nat_ge (n*y/π)
  rw [div_le_iff₀ pi_pos] at hd
  have := (abs_le.1 (arches hy d m (N+1) n hm (by omega) h0 (hd.trans (by
    have : (0:ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith [pi_pos])) hc)).2
  rw [A_split h]; linarith
theorem A_tail_first {p n : ℕ} (hp : Even p) {y : ℝ} (hy : 0 < y) (h0 : p*y ≤ π) (h : p ≤ n) :
    A p y - √3 * √(y/π)^3 * (7/2) ≤ A n y := by
  have E0 : 0 ≤ √3 * √(y/π)^3 * (7/2) := by positivity
  rcases le_or_gt (n*y) π with g | g
  · linarith [A_ge hp hy n n (by omega) h g]
  have t0 : 0 ≤ π/y := by have := pi_pos; positivity
  have f1 : ((⌊π/y⌋₊:ℕ):ℝ)*y ≤ π := by have := Nat.floor_le t0; rwa [le_div_iff₀ hy] at this
  have f2 : π < ((⌊π/y⌋₊+1:ℕ):ℝ)*y := by have := Nat.lt_floor_add_one (π/y); rw [div_lt_iff₀ hy] at this; exact_mod_cast this
  have pk : p ≤ ⌊π/y⌋₊ := by apply Nat.le_floor; rwa [le_div_iff₀ hy]
  have kn : ⌊π/y⌋₊ ≤ n := by
    have : ((⌊π/y⌋₊:ℕ):ℝ) ≤ n := le_of_mul_le_mul_right (f1.trans g.le) hy
    exact_mod_cast this
  have a := A_ge hp hy _ _ (by omega : ⌊π/y⌋₊ ≤ p + ⌊π/y⌋₊) pk f1
  have b := A_tail (m := 1) (c := 7/2) hy le_rfl (by push_cast at f2 ⊢; linarith) (by norm_num) kn
  simp only [Nat.cast_one, sqrt_one, div_one] at b
  linarith
end GrowDepth
#print axioms GrowDepth.A_tail_first
#print axioms GrowDepth.S_tail
#print axioms GrowDepth.A_first
