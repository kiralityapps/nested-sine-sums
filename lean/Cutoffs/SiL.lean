import Cutoffs.EndK
/-! The sine integral and its link to s_n. -/
open Real Finset
namespace SineSum.EndK
noncomputable def Si (z : ℝ) : ℝ := ∫ v in (0:ℝ)..z, sinc v
theorem Si_zero : Si 0 = 0 := intervalIntegral.integral_same
theorem Si_deriv (z : ℝ) : HasDerivAt Si (sinc z) z := (continuous_sinc.integral_hasStrictDerivAt 0 z).hasDerivAt
theorem sinc_le (u : ℝ) : sinc u ≤ 1 := Real.sinc_le_one u
theorem Si_lip {a b : ℝ} (h : a ≤ b) : Si b ≤ Si a + (b - a) := by
  have := grow (f := fun u => Si a + u - Si (a+u)) (f' := fun u => 1 - sinc (a+u)) (sub_nonneg.2 h) ?_ (by simp) ?_
  · rw [show a + (b-a) = b by ring] at this; linarith
  · intro u _ _
    have h1 := (Si_deriv (a+u)).comp u ((hasDerivAt_id u).const_add a)
    exact (((hasDerivAt_id u).const_add (Si a)).sub h1).congr_deriv (by simp)
  · intro u _ _; linarith [sinc_le (a+u)]
/-- past an odd multiple of π, Si never exceeds its value there -/
theorem Si_after {z0 z : ℝ} (h0 : 0 < z0) (h : z0 ≤ z) (hc : cos z0 = -1) : Si z ≤ Si z0 := by
  have := grow (f := fun u => Si z0 - Si (z0+u) - (cos (z0+u) + 1)*(z0+u)⁻¹)
    (f' := fun u => -sinc (z0+u) - (-sin (z0+u)*(z0+u)⁻¹ + (cos (z0+u) + 1)*(-1/(z0+u)^2))) (sub_nonneg.2 h) ?_ (by simp [hc]) ?_
  · rw [show z0 + (z-z0) = z by ring] at this
    have h1 : 0 ≤ (cos z + 1)*z⁻¹ := mul_nonneg (by linarith [neg_one_le_cos z]) (inv_nonneg.2 (by linarith))
    linarith
  · intro u u0 _
    have hp : 0 < z0 + u := by linarith
    have a := (hasDerivAt_id u).const_add z0
    have h1 := (Si_deriv (z0+u)).comp u a
    have h2 := ((hasDerivAt_cos (z0+u)).comp u a).add_const 1
    have h3 := a.inv hp.ne'
    exact ((h1.const_sub (Si z0)).sub (h2.mul h3)).congr_deriv (by simp)
  · intro u u0 _
    have hp : 0 < z0 + u := by linarith
    show 0 ≤ -sinc (z0+u) - (-sin (z0+u)*(z0+u)⁻¹ + (cos (z0+u) + 1)*(-1/(z0+u)^2))
    rw [sinc_of_ne_zero hp.ne']
    have : -(sin (z0+u)/(z0+u)) - (-sin (z0+u)*(z0+u)⁻¹ + (cos (z0+u) + 1)*(-1/(z0+u)^2)) = (cos (z0+u) + 1)/(z0+u)^2 := by
      field_simp; ring
    rw [this]; exact div_nonneg (by linarith [neg_one_le_cos (z0+u)]) (by positivity)
/-- s_n against the sine integral -/
theorem s_Si (n : ℕ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 6/5) : s n t ≤ Si (((n:ℝ)+1/2)*t) - t/2 + t^2/44 := by
  have hN : (0:ℝ) < (n:ℝ)+1/2 := by positivity
  have := grow (f := fun u => Si (((n:ℝ)+1/2)*u) - u/2 + u^2/44 - s n u)
    (f' := fun u => sinc (((n:ℝ)+1/2)*u)*((n:ℝ)+1/2) - 1/2 + u/22 - ∑ k ∈ range n, cos (((k:ℝ)+1)*u)) h0 ?_ (by simp [Si_zero, s_zero]) ?_
  · linarith
  · intro u _ _
    have a := (Si_deriv (((n:ℝ)+1/2)*u)).comp u ((hasDerivAt_id u).const_mul ((n:ℝ)+1/2))
    exact (((a.sub ((hasDerivAt_id u).div_const 2)).add ((hasDerivAt_pow 2 u).div_const 44)).sub (hasDerivAt_s n u)).congr_deriv (by simp; ring)
  · intro u u0 u1
    show 0 ≤ sinc (((n:ℝ)+1/2)*u)*((n:ℝ)+1/2) - 1/2 + u/22 - ∑ k ∈ range n, cos (((k:ℝ)+1)*u)
    rcases u0.eq_or_lt with rfl | u0
    · simp
    have d := dirichlet n u
    have hu : u ≤ 6/5 := u1.trans h1
    have v1 : sin (u/2) ≤ u/2 := sin_le (by linarith)
    have v2 : u/2 - (u/2)^3/6 ≤ sin (u/2) := Real.sin_ge_sub_cube (by linarith)
    have u2 : u^2 ≤ 2 := by nlinarith
    have v3 : u/2*(11/12) ≤ sin (u/2) := by nlinarith [mul_nonneg u0.le (sub_nonneg.2 u2)]
    rw [sinc_of_ne_zero (by positivity : ((n:ℝ)+1/2)*u ≠ 0)]
    have b := abs_le.1 (abs_sin_le_one (((n:ℝ)+1/2)*u))
    generalize sin (((n:ℝ)+1/2)*u) = σ at d b ⊢
    generalize sin (u/2) = v at d v1 v2 v3
    have v0 : 0 < v := by nlinarith
    have e : ∑ k ∈ range n, cos (((k:ℝ)+1)*u) = σ/(2*v) - 1/2 := by rw [eq_sub_iff_add_eq, eq_div_iff (by positivity)]; linarith
    rw [e]
    have w0 : 0 ≤ 1/(2*v) - 1/u := by rw [sub_nonneg]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have w1 : 1/(2*v) - 1/u ≤ u/22 := by
      rw [div_sub_div _ _ (by positivity) u0.ne', div_le_div_iff₀ (by positivity) (by norm_num)]
      have h3 : u - 2*v ≤ u^3/24 := by nlinarith
      have h4 : u^3/24*22 ≤ u*(2*v*u) := by nlinarith [mul_le_mul_of_nonneg_left v3 (by positivity : 0 ≤ u^2)]
      linarith
    have e2 : σ/(((n:ℝ)+1/2)*u)*((n:ℝ)+1/2) - 1/2 + u/22 - (σ/(2*v) - 1/2) = u/22 - σ*(1/(2*v) - 1/u) := by field_simp; ring
    rw [e2]; nlinarith
def tq (z : ℚ) : ℕ → ℚ
  | 0 => 0
  | i+1 => tq z i + (-1)^i*z^(2*i+1)/((2*i+1)*(Nat.factorial (2*i+1) : ℚ))
theorem tq_deriv (i : ℕ) (u : ℝ) : HasDerivAt (fun z : ℝ => ∑ j ∈ range i, (-1)^j*z^(2*j+1)/((2*j+1)*((2*j+1).factorial : ℝ)))
    (∑ j ∈ range i, (-1)^j*u^(2*j)/((2*j+1).factorial : ℝ)) u := by
  refine HasDerivAt.fun_sum fun j _ => ?_
  have hf : ((2*j+1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hj : (2*(j:ℝ)+1) ≠ 0 := by positivity
  refine (((hasDerivAt_pow (2*j+1) u).const_mul ((-1:ℝ)^j)).div_const _).congr_deriv ?_
  rw [Nat.add_sub_cancel]; push_cast; field_simp
theorem tq_cast (z : ℚ) (i : ℕ) : ((tq z i : ℚ):ℝ) = ∑ j ∈ range i, (-1)^j*(z:ℝ)^(2*j+1)/((2*j+1)*((2*j+1).factorial : ℝ)) := by
  induction i with
  | zero => simp [tq]
  | succ i ih => rw [Finset.sum_range_succ, ← ih, tq]; push_cast; ring
theorem Si_taylor {z : ℚ} (h0 : 0 ≤ z) {K : ℕ} (hK : Odd K) : Si z ≤ (tq z K : ℚ) := by
  have h0' : (0:ℝ) ≤ z := by exact_mod_cast h0
  have := grow (f := fun u => (∑ j ∈ range K, (-1)^j*u^(2*j+1)/((2*j+1)*((2*j+1).factorial : ℝ))) - Si u)
    (f' := fun u => (∑ j ∈ range K, (-1)^j*u^(2*j)/((2*j+1).factorial : ℝ)) - sinc u) h0'
    (fun u _ _ => (tq_deriv K u).sub (Si_deriv u)) (by simp [Si_zero]) ?_
  · rw [tq_cast]; linarith
  · intro u u0 _
    show 0 ≤ (∑ j ∈ range K, (-1)^j*u^(2*j)/((2*j+1).factorial : ℝ)) - sinc u
    rcases u0.eq_or_lt with rfl | u0
    · obtain ⟨k, rfl⟩ := hK
      rw [Finset.sum_range_succ']; simp
    · rw [sinc_of_ne_zero u0.ne', sub_nonneg, div_le_iff₀ u0, Finset.sum_mul]
      refine (Real.sin_lt_sum_of_pos u0 hK).le.trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
      ring
theorem Si_num {z c : ℚ} (h0 : 0 ≤ z) {K : ℕ} (hK : Odd K) (h : tq z K ≤ c) : Si z ≤ (c:ℝ) :=
  (Si_taylor h0 hK).trans (by exact_mod_cast h)
theorem k1 : tq (314159265/100000000) 11 ≤ 18519371/10000000 := by decide +kernel
theorem k3 : tq (942477795/100000000) 21 ≤ 16747618/10000000 := by decide +kernel
theorem k5 : tq (1570796325/100000000) 31 ≤ 16339649/10000000 := by decide +kernel
theorem k7 : tq (2199114855/100000000) 45 ≤ 16160856/10000000 := by decide +kernel
theorem z1 : tq (186/100) 9 ≤ 15376/10000 := by decide +kernel
theorem z3 : tq (558/100) 15 ≤ 14590/10000 := by decide +kernel
theorem z5 : tq (930/100) 21 ≤ 16740/10000 := by decide +kernel
theorem z7 : tq (1302/100) 27 ≤ 15001/10000 := by decide +kernel
end SineSum.EndK
#print axioms SineSum.EndK.Si_num
