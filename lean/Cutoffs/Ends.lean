import Cutoffs.Assemble
import Cutoffs.EndK
/-! Both ends, any number of terms. -/
open Real Finset
namespace SineSum.Fin
open SineSum.Nest (P P_pos)
open SineSum.W (gs ρ hρ)
open SineSum.Cells
theorem p1_le (p : ℕ) : 6*(p:ℝ) ≤ 20000000 * ρ^p := by
  have h : 1 + (p:ℝ)*(3/100) ≤ (1+3/100)^p := one_add_mul_le_pow (by norm_num) p
  have e : ρ = 1+3/100 := by unfold ρ; norm_num
  rw [e]; linarith [r1 p, (Nat.cast_nonneg p : (0:ℝ) ≤ p)]
theorem p3_le (p : ℕ) : 18*(p:ℝ)^3 ≤ 20000000 * ρ^p := by
  have h : 1 + (p:ℝ)*(99/10000) ≤ (1+99/10000)^p := one_add_mul_le_pow (by norm_num) p
  have p0 : (0:ℝ) ≤ p := Nat.cast_nonneg p
  have h2 : ((p:ℝ)*(99/10000))^3 ≤ ((1+99/10000:ℝ)^p)^3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
  have h3 : ((1+99/10000:ℝ)^p)^3 ≤ ρ^p := by
    rw [← pow_mul, mul_comm p 3, pow_mul]; exact pow_le_pow_left₀ (by positivity) (by unfold ρ; norm_num) p
  have h4 := h2.trans h3
  rw [mul_pow] at h4
  have : 0 ≤ (p:ℝ)^3 := by positivity
  nlinarith
theorem near_left {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (x0 : 0 < x) (x1 : x ≤ 9*(π/630)) {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ 36) : 0 < SS r n x := by
  have hp := pi_lt_d2; have hp' := pi_pos
  have s0 := s_pos hn x0 (by linarith)
  refine pos_of_near s0 (fun m _ => ?_) (fun i hi => ?_) h1 h2
  · refine (EndK.left_K (by omega) x0 (by linarith) m).trans ?_
    have := mul_le_mul_of_nonneg_right (p1_le m.natAbs) s0.le; linarith
  · have hi' : ((2*i+1:ℕ):ℝ) ≤ 69 := by exact_mod_cast (by omega : 2*i+1 ≤ 69)
    exact s_nn hn (by positivity) (by nlinarith)
theorem near_right {n : ℕ} (hn : 2 ≤ n) {y : ℝ} (y0 : 0 < y) (y1 : y ≤ 9*(π/630)) {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ 36) : 0 < SS r n (π - y) := by
  have hp := pi_lt_d2; have hp' := pi_pos
  have s0 := s_pos hn (show 0 < π - y by linarith) (by linarith)
  refine pos_of_near s0 (fun m hm => ?_) (fun i hi => ?_) h1 h2
  · refine (EndK.right_K hn y0 (by linarith) hm).trans ?_
    have := mul_le_mul_of_nonneg_right (p3_le m.natAbs) s0.le; linarith
  · have hi' : ((2*i+1:ℕ):ℝ) ≤ 69 := by exact_mod_cast (by omega : 2*i+1 ≤ 69)
    rw [EndK.s_odd_shift n ⟨i, rfl⟩]
    exact s_nn hn (by nlinarith) (by have : 0 ≤ ((2*i+1:ℕ):ℝ)*y := by positivity
                                     linarith)
theorem cL {a b : ℕ} (ha : 1 ≤ a) (hok : gs.all (okc (tL a b)) = true) {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (h0 : a*(π/630) ≤ x) (h : x ≤ b*(π/630))
    {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ 36) : 0 < SS r n x :=
  pos_of_ok hok (fun j => tL_spec hn (by omega) ha h0 h) h1 h2
theorem cR {a b : ℕ} (ha : 1 ≤ a) (hok : gs.all (okc (tR a b)) = true) {n : ℕ} (hn : 2 ≤ n) {y : ℝ} (h0 : a*(π/630) ≤ y) (h : y ≤ b*(π/630))
    {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ 36) : 0 < SS r n (π - y) :=
  pos_of_ok hok (fun j => by rw [EndK.s_odd_shift n ⟨j, rfl⟩]; exact tR_spec hn (by omega) ha h0 h) h1 h2
theorem l1 : gs.all (okc (tL 9 57)) = true := by decide +kernel
theorem l2 : gs.all (okc (tL 57 106)) = true := by decide +kernel
theorem l3 : gs.all (okc (tL 106 203)) = true := by decide +kernel
theorem q1 : gs.all (okc (tR 9 28)) = true := by decide +kernel
theorem q2 : gs.all (okc (tR 28 47)) = true := by decide +kernel
theorem q3 : gs.all (okc (tR 47 66)) = true := by decide +kernel
theorem q4 : gs.all (okc (tR 66 76)) = true := by decide +kernel
theorem q5 : gs.all (okc (tR 76 81)) = true := by decide +kernel
theorem q6 : gs.all (okc (tR 81 83)) = true := by decide +kernel
theorem q7 : gs.all (okc (tR 83 84)) = true := by decide +kernel
theorem q8 : gs.all (okc (tR 84 86)) = true := by decide +kernel
/-- **Left end**, any n ≥ 2. -/
theorem left_end {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (x0 : 0 < x) (x1 : x ≤ (203:ℕ)*(π/630)) {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ 36) : 0 < SS r n x := by
  rcases le_total x (9*(π/630)) with a | a
  · exact near_left hn x0 a h1 h2
  rcases le_total x ((57:ℕ)*(π/630)) with b | b
  · exact cL (by norm_num) l1 hn (by exact_mod_cast a) b h1 h2
  rcases le_total x ((106:ℕ)*(π/630)) with c | c
  · exact cL (by norm_num) l2 hn b c h1 h2
  · exact cL (by norm_num) l3 hn c x1 h1 h2
/-- **Right end**, any n ≥ 2. -/
theorem right_end {n : ℕ} (hn : 2 ≤ n) {y : ℝ} (y0 : 0 < y) (y1 : y ≤ (86:ℕ)*(π/630)) {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ 36) : 0 < SS r n (π - y) := by
  rcases le_total y (9*(π/630)) with a | a
  · exact near_right hn y0 a h1 h2
  rcases le_total y ((28:ℕ)*(π/630)) with b | b
  · exact cR (by norm_num) q1 hn (by exact_mod_cast a) b h1 h2
  rcases le_total y ((47:ℕ)*(π/630)) with c | c
  · exact cR (by norm_num) q2 hn b c h1 h2
  rcases le_total y ((66:ℕ)*(π/630)) with d | d
  · exact cR (by norm_num) q3 hn c d h1 h2
  rcases le_total y ((76:ℕ)*(π/630)) with e | e
  · exact cR (by norm_num) q4 hn d e h1 h2
  rcases le_total y ((81:ℕ)*(π/630)) with f | f
  · exact cR (by norm_num) q5 hn e f h1 h2
  rcases le_total y ((83:ℕ)*(π/630)) with g | g
  · exact cR (by norm_num) q6 hn f g h1 h2
  rcases le_total y ((84:ℕ)*(π/630)) with h | h
  · exact cR (by norm_num) q7 hn g h h1 h2
  · exact cR (by norm_num) q8 hn h y1 h1 h2
end SineSum.Fin
#print axioms SineSum.Fin.left_end
#print axioms SineSum.Fin.right_end
