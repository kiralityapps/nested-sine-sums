import SineSum.Basic
/-! # Part 2: `S_n(x) = 2 ∑_{m odd} J_m s_n(mx)`, with `J_m` given by its power series -/
open Real Finset Filter
open scoped Nat Topology
noncomputable section
namespace SineSum

/-- Size of the terms of the series for the Bessel value `J_m(1)`. -/
def T (m b : ℕ) : ℝ := 1 / (2 ^ (2 * b + m) * (b + m)! * b !)
/-- `J_m(1)` -/
def J (m : ℕ) : ℝ := ∑' b, (-1) ^ b * T m b

theorem T_pos (m b : ℕ) : 0 < T m b := by unfold T; positivity
theorem T_anti (m : ℕ) : Antitone (T m) := by
  refine antitone_nat_of_succ_le fun b => ?_
  unfold T
  have h1 : ((b + m)! : ℝ) ≤ ((b + 1 + m)! : ℝ) := by exact_mod_cast Nat.factorial_le (by omega)
  have h2 : ((b)! : ℝ) ≤ ((b + 1)! : ℝ) := by exact_mod_cast Nat.factorial_le (by omega)
  have h3 : (2 : ℝ) ^ (2 * b + m) ≤ 2 ^ (2 * (b + 1) + m) := pow_le_pow_right₀ (by norm_num) (by omega)
  gcongr
theorem T_summable (m : ℕ) : Summable (T m) := by
  refine Summable.of_nonneg_of_le (fun b => (T_pos m b).le) (fun b => ?_) (Real.summable_pow_div_factorial 1)
  unfold T
  rw [one_pow]
  have h1 : (1 : ℝ) ≤ ((b + m)! : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  have h3 : (1 : ℝ) ≤ 2 ^ (2 * b + m) := one_le_pow₀ (by norm_num)
  have h4 : (0 : ℝ) < (b ! : ℝ) := by positivity
  apply one_div_le_one_div_of_le h4
  have : (1 : ℝ) ≤ 2 ^ (2 * b + m) * ((b + m)! : ℝ) := one_le_mul_of_one_le_of_one_le h3 h1
  nlinarith
theorem J_hasSum (m : ℕ) : HasSum (fun b => (-1) ^ b * T m b) (J m) := by
  refine Summable.hasSum (Summable.of_norm ?_)
  simpa [abs_of_pos (T_pos m _)] using T_summable m
theorem J_ge (m k : ℕ) : ∑ i ∈ range (2 * k), (-1) ^ i * T m i ≤ J m :=
  (T_anti m).alternating_series_le_tendsto (J_hasSum m).tendsto_sum_nat k
theorem J_le (m k : ℕ) : J m ≤ ∑ i ∈ range (2 * k + 1), (-1) ^ i * T m i :=
  (T_anti m).tendsto_le_alternating_series (J_hasSum m).tendsto_sum_nat k
theorem J_nonneg (m : ℕ) : 0 ≤ J m := by simpa using J_ge m 0
/-- `q_m = 1/(2^m m!)` bounds `J_m`. -/
def q (m : ℕ) : ℝ := 1 / (2 ^ m * m !)
theorem J_le_q (m : ℕ) : J m ≤ q m := by simpa [T, q] using J_le m 0
theorem J1_ge : (44 / 100 : ℝ) ≤ J 1 := by
  refine le_trans ?_ (J_ge 1 2)
  norm_num [sum_range_succ, T, Nat.factorial]
theorem J3_ge : (391 / 20000 : ℝ) ≤ J 3 := by
  refine le_trans ?_ (J_ge 3 2)
  norm_num [sum_range_succ, T, Nat.factorial]
theorem J3_le : J 3 ≤ (39128 / 2000000 : ℝ) := by
  refine (J_le 3 1).trans ?_
  norm_num [sum_range_succ, T, Nat.factorial]

/-- `sin(sin θ)` as a double series. -/
theorem sin_sin_hasSum (θ : ℝ) :
    HasSum (fun p : ℕ × ℕ => (-1) ^ p.2 / (2 ^ (p.1 + p.2) * p.1 ! * p.2 !) * sin (((p.1 : ℝ) - p.2) * θ))
      (sin (sin θ)) := by
  let w : ℂ := Complex.exp (θ * Complex.I) / 2
  let v : ℂ := -Complex.exp (-(θ * Complex.I)) / 2
  have hw := NormedSpace.expSeries_div_hasSum_exp w
  have hv := NormedSpace.expSeries_div_hasSum_exp v
  have nw : Summable fun n => ‖w ^ n / (n ! : ℂ)‖ := by
    simpa [norm_div, norm_pow] using Real.summable_pow_div_factorial ‖w‖
  have nv : Summable fun n => ‖v ^ n / (n ! : ℂ)‖ := by
    simpa [norm_div, norm_pow] using Real.summable_pow_div_factorial ‖v‖
  have h := (summable_mul_of_summable_norm nw nv).hasSum
  rw [← tsum_mul_tsum_of_summable_norm nw nv, hw.tsum_eq, hv.tsum_eq, ← Complex.exp_eq_exp_ℂ, ← Complex.exp_add] at h
  have e : w + v = ((sin θ : ℝ) : ℂ) * Complex.I := by
    simp only [w, v]
    rw [Complex.ofReal_sin, Complex.sin]
    have := Complex.I_mul_I
    rw [neg_mul]
    linear_combination (-(Complex.exp (-(θ * Complex.I)) - Complex.exp (θ * Complex.I)) / 2) * this
  rw [e] at h
  have h2 := Complex.imCLM.hasSum h
  simp only [Complex.imCLM_apply, Complex.exp_ofReal_mul_I_im] at h2
  convert h2 using 1
  funext ⟨a, b⟩
  simp only [w, v]
  have : (Complex.exp (θ * Complex.I) / 2) ^ a / (a ! : ℂ) * ((-Complex.exp (-(θ * Complex.I)) / 2) ^ b / (b ! : ℂ)) =
      (((-1) ^ b / (2 ^ (a + b) * a ! * b !) : ℝ) : ℂ) * Complex.exp (((((a : ℝ) - b) * θ : ℝ) : ℂ) * Complex.I) := by
    have e1 : Complex.exp (((((a : ℝ) - b) * θ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (θ * Complex.I) ^ a * Complex.exp (-(θ * Complex.I)) ^ b := by
      rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [e1, div_pow, div_pow, neg_pow (Complex.exp _)]
    push_cast
    field_simp
    ring
  rw [this, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- `(a, b) ↔ (a - b, min a b)` -/
def diagEquiv : ℤ × ℕ ≃ ℕ × ℕ where
  toFun p := (p.2 + p.1.toNat, p.2 + (-p.1).toNat)
  invFun p := ((p.1 : ℤ) - p.2, min p.1 p.2)
  left_inv p := by
    obtain ⟨d, b⟩ := p
    ext <;> simp <;> omega
  right_inv p := by
    obtain ⟨a, b⟩ := p
    ext <;> simp <;> omega

/-- The expansion of `S_n` in the classical sums. Only odd `m` contribute. -/
theorem S_hasSum (n : ℕ) (x : ℝ) :
    HasSum (fun m : ℕ => (1 - (-1) ^ m) * J m * s n (m * x)) (S n x) := by
  have h1 : HasSum (fun p : ℕ × ℕ => (-1) ^ p.2 / (2 ^ (p.1 + p.2) * p.1 ! * p.2 !) * s n (((p.1 : ℝ) - p.2) * x)) (S n x) := by
    have := hasSum_sum (s := range n) fun k _ => (sin_sin_hasSum (((k : ℝ) + 1) * x)).div_const ((k : ℝ) + 1)
    unfold S
    convert this using 1
    funext p
    rw [s, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_div_assoc]
    congr 3
    ring
  have h2 := (diagEquiv.hasSum_iff.2 h1)
  let g : ℤ → ℝ := fun d => (if d < 0 then (-1) ^ d.natAbs else 1) * J d.natAbs * s n (d * x)
  have h3 : HasSum g (S n x) := by
    refine h2.prod_fiberwise fun d => ?_
    have hJ := ((J_hasSum d.natAbs).mul_left (if d < 0 then (-1 : ℝ) ^ d.natAbs else 1)).mul_right (s n (d * x))
    convert hJ using 1
    funext b
    simp only [Function.comp, diagEquiv, Equiv.coe_fn_mk, T]
    have hd : (((b + d.toNat : ℕ) : ℝ) - ((b + (-d).toNat : ℕ) : ℝ)) = (d : ℝ) := by
      have : ((b + d.toNat : ℕ) : ℤ) - ((b + (-d).toNat : ℕ) : ℤ) = d := by omega
      exact_mod_cast this
    rw [hd]
    congr 1
    split_ifs with hneg
    · have e1 : d.toNat = 0 := by omega
      have e2 : (-d).toNat = d.natAbs := by omega
      rw [e1, e2, add_zero, pow_add, show b + (b + d.natAbs) = 2 * b + d.natAbs by ring]
      field_simp
    · have e1 : d.toNat = d.natAbs := by omega
      have e2 : (-d).toNat = 0 := by omega
      rw [e1, e2, add_zero, show b + d.natAbs + b = 2 * b + d.natAbs by ring]
      field_simp
  have h4 := h3.nat_add_neg
  have g0 : g 0 = 0 := by simp [g, s_zero]
  rw [g0, add_zero] at h4
  convert h4 using 1
  funext m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [g0]
  · have a1 : ¬ ((m : ℤ) < 0) := by omega
    have a2 : (-(m : ℤ)) < 0 := by omega
    simp only [g, a1, a2, ite_true, ite_false, Int.natAbs_neg, Int.natAbs_natCast, Int.cast_neg, Int.cast_natCast,
      neg_mul, s_neg]
    ring

end SineSum
