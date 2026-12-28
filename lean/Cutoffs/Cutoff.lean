import Cutoffs.DipMain
import Cutoffs.SmallMain
/-! # Nested sines: 36 always work, 37 or more always fail. -/
open Real Finset
namespace SineSum
theorem SS_eq (r n : ℕ) (x : ℝ) : Fin.SS r n x = ∑ k ∈ Icc 1 n, sin^[r] (k*x) / k := by
  unfold Fin.SS
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]; push_cast; rfl
theorem iter_range (r : ℕ) {x : ℝ} (h0 : 0 < x) (h1 : x < π) : 0 < sin^[r] x := by
  induction r generalizing x with
  | zero => simpa
  | succ r ih =>
    rw [Function.iterate_succ_apply]
    exact ih (sin_pos_of_pos_of_lt_pi h0 h1) (lt_of_le_of_lt (sin_le_one x) (by linarith [pi_gt_three]))
/-- **36 or fewer nested sines**: every partial sum is positive on (0, π). -/
theorem nested_sine_positive {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ 36) {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (x0 : 0 < x) (x1 : x < π) :
    0 < ∑ k ∈ Icc 1 n, sin^[r] (k*x) / k := by
  have hp := pi_gt_d4; have hp2 := pi_lt_d4
  rcases hn.eq_or_lt with rfl | hn
  · simpa using iter_range r x0 x1
  rcases le_total x ((203:ℕ)*(π/630)) with a | a
  · rw [← SS_eq]; exact Fin.left_end hn x0 a h1 h2
  rcases le_total ((544:ℕ)*(π/630)) x with b | b
  · rw [← SS_eq, show x = π - (π - x) by ring]
    exact Fin.right_end hn (by linarith) (by push_cast at b ⊢; linarith) h1 h2
  push_cast at a b
  rcases Nat.lt_or_ge 30 n with c | c
  swap
  · exact Small.small (by linarith) (by linarith) h1 h2 (by omega) c
  rw [← SS_eq]
  rcases le_total x ((410:ℕ)*(π/630)) with d | d
  · exact Fin.mid_left c (by push_cast; linarith) d h1 h2
  rcases le_or_gt ((420:ℕ)*(π/630)) x with e | e
  · exact Fin.mid_right c e (by push_cast; linarith) h1 h2
  · push_cast at d e
    rw [show x = 2*π/3 - (2*π/3 - x) by ring]
    exact Fin.dip c (by linarith) (by linarith) h1 h2
set_option maxRecDepth 20000 in
theorem fails_some {r : ℕ} (hr : 37 ≤ r) : ∃ n : ℕ, 1 ≤ n ∧ ∃ x : ℝ, 0 < x ∧ x < π ∧ ∑ k ∈ Icc 1 n, sin^[r] (k*x) / k < 0 := by
  obtain ⟨x, x0, x1, hx⟩ := Nest.nested_sine_fails r hr
  exact ⟨420, Nat.succ_le_succ (Nat.zero_le _), x, x0, x1, hx⟩
/-- **The cutoff is exactly 36.** -/
theorem nested_sine_cutoff {r : ℕ} (h1 : 1 ≤ r) :
    (∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 < x → x < π → 0 < ∑ k ∈ Icc 1 n, sin^[r] (k*x) / k) ↔ r ≤ 36 := by
  constructor
  · intro h; by_contra hr; push Not at hr
    obtain ⟨n, hn, x, x0, x1, hx⟩ := fails_some hr
    exact lt_asymm hx (h n hn x x0 x1)
  · intro h2 n hn x x0 x1; exact nested_sine_positive h1 h2 hn x0 x1
end SineSum
#print axioms SineSum.nested_sine_positive
#print axioms SineSum.nested_sine_cutoff
