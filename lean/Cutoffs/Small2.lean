import Cutoffs.Small
open Real Finset
namespace SineSum.Small
open SineSum.Nest (P P_pos)
attribute [local irreducible] rows gen q NN cell LS
theorem cell_spec {p0 p1 : ℕ} (hc : cell p0 p1 = true) {t : ℝ} (h0 : (p0:ℝ)/q ≤ t) (h1 : t ≤ (p1:ℝ)/q) :
    ∀ r < 36, ∀ n : ℕ, 0 < n → n ≤ 30 → 0 < ∑ j ∈ Icc 1 n, sin^[r+1] (j*(2*arctan t)) / j := by
  intro r hr n hn hn'
  have hP := P_pos
  have hq : (0:ℝ) < q := by exact_mod_cast q_pos
  have hq2 : 0 < q^2 := pow_pos q_pos 2
  rw [cell_eq] at hc
  set τ : ℝ := ((p0+p1 : ℕ):ℝ)/(2*q) with hτ
  set c : ℝ := 2*arctan τ with hcdef
  set d : ℕ := (2*q)^2 + (p0+p1)^2 with hd
  have hd0 : 0 < d := by rw [hd]; have : 0 < (2*q)^2 := pow_pos (Nat.mul_pos (by norm_num) q_pos) 2
                         omega
  have hdR : (0:ℝ) < d := by exact_mod_cast hd0
  have hsq : (0:ℝ) < 1+τ^2 := by positivity
  have hdt : (d:ℝ) = (2*q)^2 * (1+τ^2) := by rw [hd, hτ]; push_cast; field_simp
  have hcos : cos c = (1-τ^2)/(1+τ^2) := by
    rw [hcdef, cos_two_mul, Real.cos_sq_arctan]; field_simp; ring
  have hsin : sin c = 2*τ/(1+τ^2) := by
    have h := Real.cos_sq_arctan τ
    rw [hcdef, sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    have hs := Real.sq_sqrt hsq.le
    have hs0 : 0 < √(1+τ^2) := Real.sqrt_pos.2 hsq
    field_simp; rw [hs]
  have ha : ((((2*q)^2 : ℕ) - ((p0+p1)^2 : ℕ) : ℤ) : ℝ) = d * cos c := by
    rw [hcos, hdt, hτ]; push_cast; field_simp
  have hb : (((2*(p0+p1)*(2*q) : ℕ) : ℤ) : ℝ) = d * sin c := by
    rw [hsin, hdt, hτ]; push_cast; field_simp
  have hg := gen_spec hd0 ha hb NN 1 _ _ d hd0 (by rw [Nat.cast_one, one_mul]; exact ha) (by rw [Nat.cast_one, one_mul]; exact hb)
  have hm := rows_spec 36 _ _ hc hg r hr n hn (by rw [gen_len, NN_eq]; exact hn')
  set h : ℕ := (p1 - p0) * q * P / (q^2 + p0^2) + 1 with hh
  -- distance from x to the cell centre
  have hle : (p0:ℝ) ≤ p1 := by
    have := h0.trans h1; rwa [div_le_div_iff_of_pos_right hq] at this
  have hs0 : (0:ℝ) ≤ (p0:ℝ)/q := by positivity
  have hτ0 : (p0:ℝ)/q ≤ τ := by rw [hτ, div_le_div_iff₀ hq (by positivity)]; push_cast; nlinarith
  have hw : |t - τ| ≤ ((p1:ℝ)-p0)/(2*q) := by
    have e1 : (p0:ℝ)/q = τ - ((p1:ℝ)-p0)/(2*q) := by rw [hτ]; push_cast; field_simp; ring
    have e2 : (p1:ℝ)/q = τ + ((p1:ℝ)-p0)/(2*q) := by rw [hτ]; push_cast; field_simp; ring
    rw [abs_le]; constructor <;> linarith
  have hx : |2*arctan t - c| ≤ (h:ℝ)/P := by
    have key : |arctan t - arctan τ| ≤ |t-τ|/(1+((p0:ℝ)/q)^2) := by
      rcases le_total t τ with hh1 | hh1
      · have := arctan_lip hs0 h0 hh1
        rw [abs_of_nonpos (by linarith [Real.arctan_strictMono.monotone hh1]), abs_of_nonpos (by linarith)]
        simpa using this
      · have := arctan_lip hs0 hτ0 hh1
        rw [abs_of_nonneg (by linarith [Real.arctan_strictMono.monotone hh1]), abs_of_nonneg (by linarith)]; exact this
    have k2 : |2*arctan t - c| = 2*|arctan t - arctan τ| := by
      rw [hcdef, ← mul_sub, abs_mul]; norm_num
    have k3 : |t-τ|/(1+((p0:ℝ)/q)^2) ≤ (((p1:ℝ)-p0)/(2*q))/(1+((p0:ℝ)/q)^2) := by gcongr
    have k4 : (((p1 - p0) * q * P : ℕ) : ℝ) < ((q^2+p0^2 : ℕ):ℝ) * h := by
      rw [hh]; exact_mod_cast Nat.lt_mul_div_succ _ (by omega)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by exact_mod_cast hle)] at k4
    rw [k2, le_div_iff₀ hP]
    have k5 : 2*((((p1:ℝ)-p0)/(2*q))/(1+((p0:ℝ)/q)^2)) * P = ((p1:ℝ)-p0)*q*P/((q^2+p0^2 : ℕ):ℝ) := by push_cast; field_simp
    have k6 : ((p1:ℝ)-p0)*q*P/((q^2+p0^2 : ℕ):ℝ) ≤ h := by
      rw [div_le_iff₀ (by push_cast; positivity)]; linarith
    calc 2*|arctan t - arctan τ| * P ≤ 2*((((p1:ℝ)-p0)/(2*q))/(1+((p0:ℝ)/q)^2)) * P := by gcongr; exact key.trans k3
      _ ≤ h := by rw [k5]; exact k6
  have hdiff : ∑ j ∈ Icc 1 n, sin^[r] (sin (j*c)) / j - ∑ j ∈ Icc 1 n, sin^[r+1] (j*(2*arctan t)) / j ≤ n * ((h:ℝ)/P) := by
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ j ∈ Icc 1 n, (h:ℝ)/P := by
          apply Finset.sum_le_sum; intro j hj
          have hj1 : (0:ℝ) < j := by exact_mod_cast (Finset.mem_Icc.1 hj).1
          rw [← sub_div, div_le_iff₀ hj1, ← Function.iterate_succ_apply]
          refine (le_abs_self _).trans ((iter_lip _ _ _).trans ?_)
          rw [← mul_sub, abs_mul, abs_of_pos hj1, abs_sub_comm, mul_comm]; gcongr
      _ = _ := by simp
  have : (n*h : ℝ)/P = n * ((h:ℝ)/P) := by ring
  linarith
def lastD : ℕ → List ℕ → ℕ
  | p0, [] => p0
  | _, p1 :: L => lastD p1 L
theorem cells_spec : ∀ (L : List ℕ) (p0 : ℕ), cells p0 L = true → ∀ {t : ℝ}, (p0:ℝ)/q ≤ t → t ≤ ((lastD p0 L : ℕ):ℝ)/q → L ≠ [] →
    ∀ r < 36, ∀ n : ℕ, 0 < n → n ≤ 30 → 0 < ∑ j ∈ Icc 1 n, sin^[r+1] (j*(2*arctan t)) / j
  | [], _, _, _, _, _, hn => absurd rfl hn
  | p1 :: L, p0, hc, t, h0, h1, _ => by
    simp only [cells, Bool.and_eq_true] at hc
    rcases le_total t ((p1:ℝ)/q) with h | h
    · exact cell_spec hc.1 h0 h
    · by_cases hL : L = []
      · subst hL; exact cell_spec hc.1 h0 h1
      · exact cells_spec L p1 hc.2 h h1 hL
theorem cells_app : ∀ (X Y : List ℕ) (a : ℕ), cells a X = true → cells (lastD a X) Y = true → cells a (X ++ Y) = true
  | [], _, _, _, h => h
  | p :: X, Y, a, h1, h2 => by
    rw [cells, Bool.and_eq_true] at h1
    show (cell a p && cells p (X ++ Y)) = true
    rw [h1.1, cells_app X Y p h1.2 h2]; rfl
end SineSum.Small
#print axioms SineSum.Small.cells_spec
