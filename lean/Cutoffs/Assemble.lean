import Cutoffs.Folded
import Cutoffs.Cells
/-! Weighted sums of cell bounds, for all 36 depths at once. -/
open Real Finset
namespace SineSum.Fin
open SineSum.Nest (P P_pos)
open SineSum.W (W D D_pos gs V ρ hρ)
/-- the sum we want positive -/
noncomputable def SS (r n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ range n, sin^[r] (((k:ℝ)+1)*x) / ((k:ℝ)+1)
def dotl (f : ℕ → ℤ) : ℕ → List ℤ → ℤ
  | _, [] => 0
  | j, a :: g => a * f (2*j+1) + dotl f (j+1) g
def nnl : List ℤ → Bool
  | [] => true
  | a :: g => decide (0 ≤ a) && nnl g
def okc (f : ℕ → ℤ) (p : List ℤ × ℕ) : Bool := decide (((27245*p.2*P : ℕ) : ℤ) < 10000 * dotl f 0 p.1)
def hd (g : List ℤ) : ℤ := match g with | [] => 0 | a :: _ => a
def okh (p : List ℤ × ℕ) : Bool := decide (((20000000*p.2 : ℕ) : ℤ) < hd p.1) && decide (p.1.length = 35)
theorem gs_nn : (gs.all fun p => nnl p.1) = true := by decide +kernel
theorem gs_hd : gs.all okh = true := by decide +kernel
theorem dot_le {n : ℕ} {x : ℝ} {f : ℕ → ℤ} (hf : ∀ j : ℕ, (f (2*j+1) : ℝ)/P ≤ s n (((2*j+1 : ℕ):ℝ)*x)) :
    ∀ (g : List ℤ) (j : ℕ), nnl g = true → (dotl f j g : ℝ)/P ≤ W n x (2*j+1 : ℤ) g
  | [], _, _ => by simp [dotl, W]
  | a :: g, j, h => by
    simp only [nnl, Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 := dot_le hf g (j+1) h.2
    have a0 : (0:ℝ) ≤ a := by exact_mod_cast h.1
    have h2 := mul_le_mul_of_nonneg_left (hf j) a0
    have e : (2*((j+1 : ℕ):ℤ)+1) = 2*(j:ℤ)+1+2 := by push_cast; ring
    rw [e] at h1
    simp only [dotl, W]
    have e2 : (((2*(j:ℤ)+1 : ℤ)):ℝ) = ((2*j+1 : ℕ):ℝ) := by push_cast; ring
    rw [e2, Int.cast_add, Int.cast_mul, add_div, mul_div_assoc]; linarith
theorem W_nn {n : ℕ} {x : ℝ} : ∀ (g : List ℤ) (j : ℕ), nnl g = true → (∀ i : ℕ, i < j + g.length → 0 ≤ s n (((2*i+1 : ℕ):ℝ)*x)) →
    0 ≤ W n x (2*j+1 : ℤ) g
  | [], _, _, _ => by simp [W]
  | a :: g, j, h, hs => by
    simp only [nnl, Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 := W_nn g (j+1) h.2 (fun i hi => hs i (by simp only [List.length_cons]; omega))
    have a0 : (0:ℝ) ≤ a := by exact_mod_cast h.1
    have e : (2*((j+1 : ℕ):ℤ)+1) = 2*(j:ℤ)+1+2 := by push_cast; ring
    rw [e] at h1
    have e2 : (((2*(j:ℤ)+1 : ℤ)):ℝ) = ((2*j+1 : ℕ):ℝ) := by push_cast; ring
    simp only [W]; rw [e2]
    have := mul_nonneg a0 (hs j (by simp)); linarith
theorem r1 (k : ℕ) : 1 ≤ ρ^k := one_le_pow₀ hρ
/-- a passed cell check gives a positive sum at every depth -/
theorem pos_of_ok {f : ℕ → ℤ} (hok : gs.all (okc f) = true) {n : ℕ} {x : ℝ}
    (hf : ∀ j : ℕ, (f (2*j+1) : ℝ)/P ≤ s n (((2*j+1 : ℕ):ℝ)*x)) {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ 36) : 0 < SS r n x := by
  obtain ⟨p, hp, hv⟩ := V h1 h2
  have B0 : (0:ℝ) ≤ B := by unfold B; norm_num
  have hv := hv n x B0 (fun m _ => (abs_s_le n _).trans (le_mul_of_one_le_right B0 (r1 _)))
  have h3 := dot_le hf p.1 0 (List.all_eq_true.1 gs_nn p hp)
  have h4 := List.all_eq_true.1 hok p hp
  simp only [okc, decide_eq_true_eq] at h4
  have h5 : ((27245*p.2*P : ℕ):ℝ) < 10000 * (dotl f 0 p.1 : ℝ) := by exact_mod_cast h4
  have hP := P_pos; have hD := D_pos
  have e : (2*((0:ℕ):ℤ)+1) = 1 := by norm_num
  rw [e, div_le_iff₀ hP] at h3
  have h6 : B * p.2 < W n x 1 p.1 := by
    have : B * p.2 * P < W n x 1 p.1 * P := by unfold B; push_cast at h5; linarith
    exact lt_of_mul_lt_mul_right this hP.le
  have h7 := (abs_le.1 hv).1
  have h8 : 0 < (W n x 1 p.1 - B * p.2)/D := div_pos (by linarith) hD
  have e3 : (W n x 1 p.1 - B * p.2)/D = W n x 1 p.1/D - B*((p.2:ℕ)/D) := by ring
  unfold SS; linarith
/-- close to an end the first wave beats the tracked error -/
theorem pos_of_near {n : ℕ} {x : ℝ} (h0 : 0 < s n x) (hK : ∀ m : ℤ, Odd m → |s n (m*x)| ≤ 20000000 * s n x * ρ^m.natAbs)
    (hs : ∀ i : ℕ, i < 35 → 0 ≤ s n (((2*i+1 : ℕ):ℝ)*x)) {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ 36) : 0 < SS r n x := by
  obtain ⟨p, hp, hv⟩ := V h1 h2
  have hv := hv n x (by positivity : 0 ≤ 20000000 * s n x) hK
  have h4 := List.all_eq_true.1 gs_hd p hp
  have h5 := List.all_eq_true.1 gs_nn p hp
  simp only [okh, Bool.and_eq_true, decide_eq_true_eq] at h4
  obtain ⟨g, ε⟩ := p
  cases g with
  | nil => simp at h4
  | cons a g =>
    simp only [hd, List.length_cons] at h4
    simp only [nnl, Bool.and_eq_true] at h5
    have h6 := W_nn (n := n) (x := x) g 1 h5.2 (fun i hi => hs i (by omega))
    have e : (2*((1:ℕ):ℤ)+1) = 1+2 := by norm_num
    rw [e] at h6
    have h7 : W n x 1 (a :: g) = a * s n x + W n x (1+2) g := by simp [W]
    have h8 : ((20000000*ε : ℕ):ℝ) < a := by exact_mod_cast h4.1
    have hD := D_pos
    have h9 := (abs_le.1 hv).1
    simp only [h7] at h9
    have h10 : 0 < ((a:ℝ) - 20000000*ε) * s n x / D := by push_cast at h8; exact div_pos (mul_pos (by linarith) h0) hD
    have h11 : 0 ≤ W n x (1+2) g / D := div_nonneg h6 hD.le
    have e3 : ((a:ℝ) * s n x + W n x (1+2) g)/D - 20000000 * s n x*(ε/D) = ((a:ℝ) - 20000000*ε) * s n x / D + W n x (1+2) g / D := by ring
    unfold SS; linarith
end SineSum.Fin
#print axioms SineSum.Fin.pos_of_near
