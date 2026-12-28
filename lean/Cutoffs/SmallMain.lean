import Cutoffs.SmallC0
import Cutoffs.SmallC1
import Cutoffs.SmallC2
import Cutoffs.SmallC3
open Real Finset
namespace SineSum.Small
theorem small_t {t : ℝ} (h0 : ((2252:ℕ):ℝ)/q ≤ t) (h1 : t ≤ ((19251:ℕ):ℝ)/q) :
    ∀ r < 36, ∀ n : ℕ, 0 < n → n ≤ 30 → 0 < ∑ j ∈ Icc 1 n, sin^[r+1] (j*(2*arctan t)) / j := by
  intro r hr n hn hn'
  rcases le_total t (((5129:ℕ):ℝ)/q) with k1 | k1
  · exact cells_spec _ _ c0 h0 k1 (by simp) r hr n hn hn'
  rcases le_total t (((6738:ℕ):ℝ)/q) with k2 | k2
  · exact cells_spec _ _ c1 k1 k2 (by simp) r hr n hn hn'
  rcases le_total t (((9334:ℕ):ℝ)/q) with k3 | k3
  · exact cells_spec _ _ c2 k2 k3 (by simp) r hr n hn hn'
  · exact cells_spec _ _ c3 k3 h1 (by simp) r hr n hn hn'
/-- **Small n.** Up to 36 nested sines, up to 30 terms, x from 1.01 to 2.715: the sum is positive. -/
theorem small {x : ℝ} (h0 : 101/100 ≤ x) (h1 : x ≤ 2715/1000) {r n : ℕ} (hr : 1 ≤ r) (hr' : r ≤ 36) (hn : 1 ≤ n) (hn' : n ≤ 30) :
    0 < ∑ j ∈ Icc 1 n, sin^[r] (j*x) / j := by
  have hpi := pi_gt_three
  have hpi' : (3.1415:ℝ) < π := pi_gt_d4
  have hc : 0 < cos (x/2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hx : 2*arctan (tan (x/2)) = x := by rw [arctan_tan (by linarith) (by linarith)]; ring
  have mono : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v < π/2 → tan u ≤ tan v := fun a b c =>
    (Real.strictMonoOn_tan.monotoneOn) ⟨by linarith, by linarith⟩ ⟨by linarith, c⟩ b
  have L : (((2252:ℕ):ℝ)/q) ≤ tan (101/200) := by
    have c0 : 0 < cos (101/200:ℝ) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have s := Nest.sin_ge7 (y := 101/200) (by norm_num)
    have s' : (4837/10000:ℝ) ≤ sin (101/200) := le_trans (by norm_num) s
    have e := sin_sq_add_cos_sq (101/200:ℝ)
    have cu : cos (101/200:ℝ) ≤ 8753/10000 := by
      by_contra h; push Not at h; nlinarith
    rw [tan_eq_sin_div_cos, le_div_iff₀ c0]; norm_num [q]; nlinarith
  have U : tan (2715/2000) ≤ (((19251:ℕ):ℝ)/q) := by
    have c0 : 0 < cos (2715/2000:ℝ) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have s := Nest.sin_le9 (y := 2715/4000) (by norm_num)
    have s' : sin (2715/4000:ℝ) ≤ 62785/100000 := s.trans (by norm_num)
    have s0 : 0 ≤ sin (2715/4000:ℝ) := sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith)
    have e : cos (2715/2000:ℝ) = 1 - 2*sin (2715/4000)^2 := by
      rw [show (2715/2000:ℝ) = 2*(2715/4000) by norm_num, cos_two_mul, cos_sq']; ring
    have cl : (2115/10000:ℝ) ≤ cos (2715/2000) := by rw [e]; nlinarith
    have e2 := sin_sq_add_cos_sq (2715/2000:ℝ)
    have su : sin (2715/2000:ℝ) ≤ 9775/10000 := by
      by_contra h; push Not at h; nlinarith
    rw [tan_eq_sin_div_cos, div_le_iff₀ c0]; norm_num [q]; nlinarith
  obtain ⟨r, rfl⟩ : ∃ k, r = k+1 := ⟨r-1, by omega⟩
  have := small_t (L.trans (mono (u := 101/200) (v := x/2) (by norm_num) (by linarith) (by linarith))) ((mono (u := x/2) (v := 2715/2000) (by linarith) (by linarith) (by linarith)).trans U) r (by omega) n hn hn'
  rwa [hx] at this
end SineSum.Small
#print axioms SineSum.Small.small
