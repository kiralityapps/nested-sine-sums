import Cutoffs.WMain
import SineSum.Main
/-! From certified waves to the sums S_n(x) = ∑ sin^[r](k x)/k. -/
open Complex Finset
namespace SineSum.W
/-- odd part, summed with weights 1/k -/
noncomputable def Lam (n : ℕ) (x : ℝ) (f : ℝ → ℂ) : ℂ := ∑ k ∈ range n, (f (((k:ℝ)+1)*x) - f (-(((k:ℝ)+1)*x))) / (2*((k:ℂ)+1))
theorem e_sub (m : ℤ) (θ : ℝ) : cexp ((m:ℂ) * (θ:ℝ) * I) - cexp ((m:ℂ) * ((-θ : ℝ)) * I) = 2 * I * ((Real.sin (m*θ) : ℝ) : ℂ) := by
  rw [Complex.ofReal_sin, Complex.sin]
  have h1 : ((m:ℂ) * ((-θ:ℝ):ℂ) * I) = -(((m*θ:ℝ)):ℂ) * I := by push_cast; ring
  have h2 : ((m:ℂ) * (θ:ℂ) * I) = (((m*θ:ℝ)):ℂ) * I := by push_cast; ring
  rw [h1, h2]
  linear_combination (cexp (((m*θ:ℝ):ℂ) * I) - cexp (-((m*θ:ℝ):ℂ) * I)) * I_sq
theorem Lam_wave (n : ℕ) (x : ℝ) (c : ℂ) (m : ℤ) :
    ∑ k ∈ range n, (c * cexp ((m:ℂ) * ((((k:ℝ)+1)*x : ℝ)) * I) - c * cexp ((m:ℂ) * ((-(((k:ℝ)+1)*x) : ℝ)) * I)) / (2*((k:ℂ)+1))
      = c * (I * ((s n (m*x) : ℝ) : ℂ)) := by
  unfold s; rw [Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (k:ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [← mul_sub, e_sub, show (m:ℝ) * (((k:ℝ)+1)*x) = ((k:ℝ)+1)*(m*x) by ring]
  push_cast; field_simp
/-- **Error transfer.** -/
theorem Lam_le {M C : ℝ} {f : ℝ → ℂ} (h : Wn ρ M f) (n : ℕ) (x : ℝ) (hC : ∀ m : ℤ, |s n (m*x)| ≤ C * ρ ^ m.natAbs) :
    ‖Lam n x f‖ ≤ C * M := by
  have C0 : 0 ≤ C := by have := (abs_nonneg _).trans (hC 0); simpa using this
  obtain ⟨ι, c, m, a, b, d⟩ := h
  have hs : HasSum (fun i => c i * (I * ((s n (m i * x) : ℝ) : ℂ))) (Lam n x f) := by
    have := hasSum_sum (s := range n) (fun k _ => ((d (((k:ℝ)+1)*x)).sub (d (-(((k:ℝ)+1)*x)))).div_const (2*((k:ℂ)+1)))
    simp only [Lam_wave] at this; exact this
  refine (hs.norm_le_of_bounded (a.hasSum.mul_left C) fun i => ?_).trans (mul_le_mul_of_nonneg_left b C0)
  rw [norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  calc _ ≤ ‖c i‖ * (C * ρ ^ (m i).natAbs) := mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
    _ = _ := by ring
theorem e_pi (m : ℤ) (θ : ℝ) : cexp ((m:ℂ) * ((θ + Real.pi : ℝ)) * I) = (-1)^m * cexp ((m:ℂ) * (θ:ℝ) * I) := by
  rw [show (m:ℂ) * ((θ + Real.pi : ℝ):ℂ) * I = m * (Real.pi * I) + (m:ℂ) * θ * I by push_cast; ring, Complex.exp_add,
    Complex.exp_intCast_mul, Complex.exp_pi_mul_I]
/-- if f changes sign under θ ↦ θ+π, only the odd waves count -/
theorem Lam_odd {M C : ℝ} {f : ℝ → ℂ} (h : Wn ρ M f) (hf : ∀ θ, f (θ + Real.pi) = -f θ) (n : ℕ) (x : ℝ) (C0 : 0 ≤ C)
    (hC : ∀ m : ℤ, Odd m → |s n (m*x)| ≤ C * ρ ^ m.natAbs) : ‖Lam n x f‖ ≤ C * M := by
  classical
  obtain ⟨ι, c, m, a, b, d⟩ := h
  have d' : ∀ θ : ℝ, HasSum (fun i => (if Odd (m i) then c i else 0) * cexp ((m i : ℂ) * θ * I)) (f θ) := by
    intro θ
    have h1 := ((d θ).sub (d (θ + Real.pi))).div_const 2
    rw [hf, show (f θ - -f θ)/2 = f θ by ring] at h1
    have e0 : (fun i => (if Odd (m i) then c i else 0) * cexp ((m i : ℂ) * θ * I)) =
        fun i => (c i * cexp ((m i : ℂ) * θ * I) - c i * cexp ((m i : ℂ) * ((θ + Real.pi : ℝ)) * I)) / 2 := by
      funext i
      rw [e_pi]
      rcases Int.even_or_odd (m i) with h2 | h2
      · rw [h2.neg_one_zpow, if_neg (Int.not_odd_iff_even.2 h2)]; ring
      · rw [h2.neg_one_zpow, if_pos h2]; ring
    rw [e0]; exact h1
  have hs : HasSum (fun i => (if Odd (m i) then c i else 0) * (I * ((s n (m i * x) : ℝ) : ℂ))) (Lam n x f) := by
    have := hasSum_sum (s := range n) (fun k _ => ((d' (((k:ℝ)+1)*x)).sub (d' (-(((k:ℝ)+1)*x)))).div_const (2*((k:ℂ)+1)))
    simp only [Lam_wave] at this; exact this
  refine (hs.norm_le_of_bounded (a.hasSum.mul_left C) fun i => ?_).trans (mul_le_mul_of_nonneg_left b C0)
  have r0 : 0 ≤ ρ := by have := hρ; linarith
  by_cases h2 : Odd (m i)
  · rw [if_pos h2, norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ ‖c i‖ * (C * ρ ^ (m i).natAbs) := mul_le_mul_of_nonneg_left (hC _ h2) (norm_nonneg _)
      _ = _ := by ring
  · rw [if_neg h2, zero_mul, norm_zero]; positivity
/-- the finite wave sum -/
noncomputable def W (n : ℕ) (x : ℝ) : ℤ → List ℤ → ℝ
  | _, [] => 0
  | K, a :: A => a * s n (K*x) + W n x (K+2) A
theorem Lam_add (n x) (f g : ℝ → ℂ) : Lam n x (fun θ => f θ + g θ) = Lam n x f + Lam n x g := by
  unfold Lam; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
theorem Lam_sub (n x) (f g : ℝ → ℂ) : Lam n x (fun θ => f θ - g θ) = Lam n x f - Lam n x g := by
  unfold Lam; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
theorem Lam_div (n x) (f : ℝ → ℂ) (z : ℂ) : Lam n x (fun θ => f θ / z) = Lam n x f / z := by
  unfold Lam; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by ring
theorem Lam_tp (n : ℕ) (x : ℝ) : ∀ (A : List ℤ) (K : ℤ), Lam n x (tp K A) = I * ((W n x K A : ℝ) : ℂ)
  | [], K => by simp [Lam, tp, W]
  | a :: A, K => by
    have : tp K (a :: A) = fun θ => a * e K θ + tp (K+2) A θ := rfl
    rw [this, Lam_add, Lam_tp n x A (K+2)]
    have h := Lam_wave n x (a:ℂ) K
    unfold Lam e; rw [h]; simp only [W]; push_cast; ring
theorem Lam_F (n : ℕ) (x : ℝ) (F : ℝ → ℝ) (hF : ∀ θ, F (-θ) = -F θ) :
    Lam n x (fun θ => I * ((F θ : ℝ) : ℂ)) = I * ((∑ k ∈ range n, F (((k:ℝ)+1)*x) / ((k:ℝ)+1) : ℝ) : ℂ) := by
  unfold Lam; rw [Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (k:ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  simp only [hF]; push_cast; field_simp; ring
/-! folding ±m -/
def rn : List ℤ → List ℤ
  | [] => []
  | a :: A => rn A ++ [-a]
theorem rn_len : ∀ A, (rn A).length = A.length
  | [] => rfl
  | a :: A => by simp [rn, rn_len A]
theorem W_app (n x) : ∀ (X Y : List ℤ) (K : ℤ), W n x K (X ++ Y) = W n x K X + W n x (K + 2*X.length) Y
  | [], Y, K => by simp [W]
  | a :: X, Y, K => by
    simp only [List.cons_append, W, W_app n x X Y, List.length_cons]
    rw [show K + 2 + 2*(X.length:ℤ) = K + 2*((X.length + 1 : ℕ):ℤ) by push_cast; ring]; ring
theorem W_rn (n x) : ∀ (b : List ℤ) (K : ℤ), W n x (-(K + 2*b.length - 2)) (rn b) = W n x K b
  | [], K => by simp [rn, W]
  | c :: b, K => by
    have h := W_rn n x b (K+2)
    simp only [rn, W_app, W, rn_len, List.length_cons]
    rw [show -(K + 2*((b.length + 1 : ℕ):ℤ) - 2) = -(K + 2 + 2*(b.length:ℤ) - 2) by push_cast; ring, h,
      show -(K + 2 + 2*(b.length:ℤ) - 2) + 2*(b.length:ℤ) = -K by ring]
    rw [show (((-K : ℤ)):ℝ)*x = -(K*x) by push_cast; ring, s_neg]; push_cast; ring
theorem tp_pi (θ : ℝ) : ∀ (A : List ℤ) (K : ℤ), Odd K → tp K A (θ + Real.pi) = -tp K A θ
  | [], K, _ => by simp [tp]
  | a :: A, K, h => by
    have h2 : Odd (K+2) := by obtain ⟨j, hj⟩ := h; exact ⟨j+1, by omega⟩
    simp only [tp, tp_pi θ A (K+2) h2, e]; rw [e_pi, h.neg_one_zpow]; ring
theorem sin_it_neg (r : ℕ) (θ : ℝ) : Real.sin^[r] (-θ) = -Real.sin^[r] θ := by
  induction r generalizing θ with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Real.sin_neg, ih]
theorem W_ladd (n x) (A B : List ℤ) : ∀ K : ℤ, W n x K (ladd A B) = W n x K A + W n x K B := by
  induction A generalizing B with
  | nil => intro K; simp [ladd, W]
  | cons a A ih =>
    intro K
    cases B with
    | nil => simp [ladd, W]
    | cons b B => simp only [ladd, W, ih]; push_cast; ring
/-- **Bridge.** `g` lists twice the sine coefficients (times D) of the harmonics 1, 3, 5, … -/
theorem bridge {A c b g : List ℤ} {ε r : ℕ} (h : Rep (-69) A ε (fun θ => I * ((Real.sin^[r] θ : ℝ) : ℂ))) (hA : A = rn c ++ b) (hb : c.length = 35)
    (hg : g = ladd c b) (hr : 1 ≤ r) (n : ℕ) (x : ℝ) {C : ℝ} (C0 : 0 ≤ C) (hC : ∀ m : ℤ, Odd m → |s n (m*x)| ≤ C * ρ ^ m.natAbs) :
    |∑ k ∈ range n, Real.sin^[r] (((k:ℝ)+1)*x) / ((k:ℝ)+1) - W n x 1 g / D| ≤ C * (ε / D) := by
  have hF : ∀ θ : ℝ, Real.sin^[r] (θ + Real.pi) = -Real.sin^[r] θ := by
    obtain ⟨j, rfl⟩ : ∃ j, r = j+1 := ⟨r-1, by omega⟩
    intro θ; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Real.sin_add_pi, sin_it_neg]
  have h1 := Lam_odd h (fun θ => by simp only [hF, tp_pi θ A (-69) (by decide)]; push_cast; ring) n x C0 hC
  rw [Lam_sub, Lam_div, Lam_tp, Lam_F n x _ (sin_it_neg r)] at h1
  have e1 : W n x (-69) A = W n x 1 g := by
    have h2 := W_rn n x c 1
    rw [hA, hg, W_app, W_ladd, rn_len, hb]; rw [hb] at h2; norm_num at h2 ⊢; rw [h2]
  rw [e1] at h1
  have e2 : ∀ u v : ℝ, I * (u:ℂ) - I * (v:ℂ) / (D:ℂ) = I * ((u - v / D : ℝ) : ℂ) := fun u v => by push_cast; ring
  rw [e2, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at h1; exact h1
end SineSum.W
#print axioms SineSum.W.bridge
