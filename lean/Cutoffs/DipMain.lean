import Cutoffs.Dip
/-! The dip, all depths. -/
open Real Finset
namespace SineSum.Fin
open SineSum.W (W D D_pos gs V ρ hρ)
open SineSum.EndK
def sumL : List ℤ → ℤ
  | [] => 0
  | a :: g => a + sumL g
def chkN (Cp Cm A G a b c d t : ℤ) : Bool :=
  decide (3*b+5*c+7*d ≤ a) &&
  (decide (130940120*A < 63*(52359877*Cp - 52359878*Cm - 272450000*t - 10*(18519372*a + 16747619*b + 16339650*c + 16160857*d))) ||
   (decide (0 < 52359877*Cp - 52359878*Cm - 272450000*t - 10*(18519372*a + 16747619*b + 16339650*c + 16160857*d)) &&
    decide (130940120*A < 63*(52359877*Cp - 52359878*Cm - 272450000*t - 10000*(15376*a + 14590*b + 16740*c + 15001*d))) &&
    decide (6547006*A ≤ 2852000*G)))
def chkE (p : List ℤ × ℕ) : Bool :=
  match p.1 with
  | a1::a3::a5::a7::a9::a11::a13::a15::a17::a19::a21::a23::R =>
    chkN (a1+a7+a13+a19) (a5+a11+a17+a23) (a1+a5+a7+a11+a13+a17+a19+a23)
      (a1+3*a3+5*a5+7*a7+9*a9+11*a11+13*a13+15*a15+17*a17+19*a19+21*a21+23*a23) a3 a9 a15 a21 (sumL R + p.2)
  | _ => false
theorem gs_E : gs.all chkE = true := by decide +kernel
theorem W_low (n : ℕ) (x : ℝ) : ∀ (g : List ℤ) (K : ℤ), nnl g = true → -(B*(sumL g : ℝ)) ≤ W n x K g
  | [], K, _ => by simp [sumL, W]
  | a :: g, K, h => by
    simp only [nnl, Bool.and_eq_true, decide_eq_true_eq] at h
    have a0 : (0:ℝ) ≤ a := by exact_mod_cast h.1
    have h1 := W_low n x g (K+2) h.2
    have h2 := mul_le_mul_of_nonneg_left (abs_le.1 (abs_s_le n (K*x))).1 a0
    simp only [W, sumL]; push_cast; linarith
/-- the real inequality behind `chkN` -/
theorem chkN_spec {Cp Cm A G a b c d t : ℤ} (h : chkN Cp Cm A G a b c d t = true) (hb : (0:ℝ) ≤ b) (hc : (0:ℝ) ≤ c) (hd : (0:ℝ) ≤ d)
    (hA : (0:ℝ) ≤ A) (hG : (0:ℝ) ≤ G) {N ε : ℝ} (hN : 63/2 ≤ N) (e0 : 0 < ε) :
    B*t < 52359877/100000000*Cp - 52359878/100000000*Cm - κ/N*A + 46/100*G*ε - Φ a b c d (N*ε) := by
  unfold chkN at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have N0 : 0 < N := by linarith
  have h1' : 3*(b:ℝ)+5*c+7*d ≤ a := by exact_mod_cast h1
  have T0 : 0 ≤ N*ε := by positivity
  have f1 := Φ_all hb hc hd h1' T0
  have Gε : 0 ≤ 46/100*(G:ℝ)*ε := by positivity
  have cost : κ/N*A ≤ κ*A/(63/2) := by
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_left (by unfold κ; positivity) (by norm_num) hN
  unfold κ at cost ⊢
  rcases h2 with h2 | ⟨⟨h3, h4⟩, h5⟩
  · have h2' : (130940120*A : ℝ) < 63*(52359877*Cp - 52359878*Cm - 272450000*t - 10*(18519372*a + 16747619*b + 16339650*c + 16160857*d)) := by exact_mod_cast h2
    unfold P1 at f1; unfold B; linarith
  · have h3' : (0:ℝ) < 52359877*Cp - 52359878*Cm - 272450000*t - 10*(18519372*a + 16747619*b + 16339650*c + 16160857*d) := by exact_mod_cast h3
    have h4' : (130940120*A : ℝ) < 63*(52359877*Cp - 52359878*Cm - 272450000*t - 10000*(15376*a + 14590*b + 16740*c + 15001*d)) := by exact_mod_cast h4
    have h5' : (6547006*A : ℝ) ≤ 2852000*G := by exact_mod_cast h5
    rcases le_total (N*ε) (62/100) with hT | hT
    · have f0 := Φ_low hb hc hd h1' T0 hT
      unfold P0 at f0; unfold B; linarith
    · have : 6547006/10000000/N*(A:ℝ) ≤ 46/100*(G:ℝ)*ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ N0]
        have := mul_le_mul_of_nonneg_left hT hG
        linarith
      unfold P1 at f1; unfold B; linarith
theorem dip {n : ℕ} (hn : 31 ≤ n) {ε : ℝ} (e0 : 0 < ε) (e1 : ε ≤ 10*(π/630)) {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ 36) : 0 < SS r n (2*π/3 - ε) := by
  obtain ⟨p, hp, hv⟩ := V h1 h2
  have B0 : (0:ℝ) ≤ B := by unfold B; norm_num
  have hv := hv n (2*π/3 - ε) B0 (fun m _ => (abs_s_le n _).trans (le_mul_of_one_le_right B0 (r1 _)))
  have hE := List.all_eq_true.1 gs_E p hp
  have hnn := List.all_eq_true.1 gs_nn p hp
  have hn' : (31:ℝ) ≤ n := by exact_mod_cast hn
  have e2 : ε ≤ 5/100 := by linarith [pi_lt_d2]
  have hD := D_pos
  obtain ⟨g, e⟩ := p
  unfold chkE at hE
  dsimp only at hE hnn hv
  split at hE
  swap; · exact absurd hE (by simp)
  rename_i a1 a3 a5 a7 a9 a11 a13 a15 a17 a19 a21 a23 R _hx
  simp only [nnl, Bool.and_eq_true, decide_eq_true_eq] at hnn
  obtain ⟨p1, p3, p5, p7, p9, p11, p13, p15, p17, p19, p21, p23, pR⟩ := hnn
  have q1 : (0:ℝ) ≤ a1 := by exact_mod_cast p1
  have q3 : (0:ℝ) ≤ a3 := by exact_mod_cast p3
  have q5 : (0:ℝ) ≤ a5 := by exact_mod_cast p5
  have q7 : (0:ℝ) ≤ a7 := by exact_mod_cast p7
  have q9 : (0:ℝ) ≤ a9 := by exact_mod_cast p9
  have q11 : (0:ℝ) ≤ a11 := by exact_mod_cast p11
  have q13 : (0:ℝ) ≤ a13 := by exact_mod_cast p13
  have q15 : (0:ℝ) ≤ a15 := by exact_mod_cast p15
  have q17 : (0:ℝ) ≤ a17 := by exact_mod_cast p17
  have q19 : (0:ℝ) ≤ a19 := by exact_mod_cast p19
  have q21 : (0:ℝ) ≤ a21 := by exact_mod_cast p21
  have q23 : (0:ℝ) ≤ a23 := by exact_mod_cast p23
  have key := chkN_spec hE q9 q15 q21 (by push_cast; positivity) (by push_cast; positivity) (show 63/2 ≤ (n:ℝ)+1/2 by linarith) e0
  have l1 := mul_le_mul_of_nonneg_left (mod1 hn 0 e0 (by push_cast; linarith)) q1
  have l7 := mul_le_mul_of_nonneg_left (mod1 hn 2 e0 (by push_cast; linarith)) q7
  have l13 := mul_le_mul_of_nonneg_left (mod1 hn 4 e0 (by push_cast; linarith)) q13
  have l19 := mul_le_mul_of_nonneg_left (mod1 hn 6 e0 (by push_cast; linarith)) q19
  have l5 := mul_le_mul_of_nonneg_left (mod2 (n := n) 1 e0 (by push_cast; linarith)) q5
  have l11 := mul_le_mul_of_nonneg_left (mod2 (n := n) 3 e0 (by push_cast; linarith)) q11
  have l17 := mul_le_mul_of_nonneg_left (mod2 (n := n) 5 e0 (by push_cast; linarith)) q17
  have l23 := mul_le_mul_of_nonneg_left (mod2 (n := n) 7 e0 (by push_cast; linarith)) q23
  have l3 := mul_le_mul_of_nonneg_left (mod0 (n := n) (i := 1) (by decide) e0 (by push_cast; linarith)) q3
  have l9 := mul_le_mul_of_nonneg_left (mod0 (n := n) (i := 3) (by decide) e0 (by push_cast; linarith)) q9
  have l15 := mul_le_mul_of_nonneg_left (mod0 (n := n) (i := 5) (by decide) e0 (by push_cast; linarith)) q15
  have l21 := mul_le_mul_of_nonneg_left (mod0 (n := n) (i := 7) (by decide) e0 (by push_cast; linarith)) q21
  have lR := W_low n (2*π/3 - ε) R 25 pR
  norm_num at l1 l3 l5 l7 l9 l11 l13 l15 l17 l19 l21 l23
  have eW : W n (2*π/3 - ε) 1 (a1::a3::a5::a7::a9::a11::a13::a15::a17::a19::a21::a23::R) =
      a1*s n (2*π/3 - ε) + a3*s n (3*(2*π/3 - ε)) + a5*s n (5*(2*π/3 - ε)) + a7*s n (7*(2*π/3 - ε)) + a9*s n (9*(2*π/3 - ε))
      + a11*s n (11*(2*π/3 - ε)) + a13*s n (13*(2*π/3 - ε)) + a15*s n (15*(2*π/3 - ε)) + a17*s n (17*(2*π/3 - ε)) + a19*s n (19*(2*π/3 - ε))
      + a21*s n (21*(2*π/3 - ε)) + a23*s n (23*(2*π/3 - ε)) + W n (2*π/3 - ε) 25 R := by
    simp only [W]; norm_num [add_assoc]
  unfold Φ at key
  push_cast at key
  have fin : B*e < W n (2*π/3 - ε) 1 (a1::a3::a5::a7::a9::a11::a13::a15::a17::a19::a21::a23::R) := by
    rw [eW]; linarith
  have h7 := (abs_le.1 hv).1
  generalize W n (2*π/3 - ε) 1 (a1::a3::a5::a7::a9::a11::a13::a15::a17::a19::a21::a23::R) = w at fin h7
  have h8 : 0 < (w - B*e)/D := div_pos (by linarith) hD
  have e3 : (w - B*e)/D = w/D - B*((e:ℕ)/D) := by ring
  unfold SS; linarith
end SineSum.Fin
#print axioms SineSum.Fin.dip
