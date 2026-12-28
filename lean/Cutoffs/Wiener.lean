import Mathlib
/-! Absolutely convergent trigonometric series with a weighted norm bound. -/
open Complex Finset
namespace SineSum.W
/-- `Wn ρ M f`: f(θ) = ∑ c_i e^{i m_i θ} with ∑ |c_i| ρ^|m_i| ≤ M -/
def Wn (ρ M : ℝ) (f : ℝ → ℂ) : Prop :=
  ∃ (ι : Type) (c : ι → ℂ) (m : ι → ℤ), Summable (fun i => ‖c i‖ * ρ ^ (m i).natAbs) ∧
    ∑' i, ‖c i‖ * ρ ^ (m i).natAbs ≤ M ∧ ∀ θ : ℝ, HasSum (fun i => c i * cexp ((m i : ℂ) * θ * I)) (f θ)
variable {ρ M N : ℝ} {f g : ℝ → ℂ}

theorem norm_e (m : ℤ) (θ : ℝ) : ‖cexp ((m : ℂ) * θ * I)‖ = 1 := by
  have : (m : ℂ) * θ * I = ((m * θ : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, norm_exp_ofReal_mul_I]
theorem Wn.mono (h : Wn ρ M f) (hMN : M ≤ N) : Wn ρ N f := by
  obtain ⟨ι, c, m, a, b, d⟩ := h; exact ⟨ι, c, m, a, b.trans hMN, d⟩
theorem Wn.congr (h : Wn ρ M f) (e : ∀ θ, f θ = g θ) : Wn ρ M g := by
  rwa [show g = f from funext fun θ => (e θ).symm]
theorem Wn.nonneg (hρ : 1 ≤ ρ) (h : Wn ρ M f) : 0 ≤ M := by
  obtain ⟨ι, c, m, a, b, d⟩ := h; exact (tsum_nonneg fun i => by positivity).trans b
theorem Wn.single (c : ℂ) (m : ℤ) : Wn ρ (‖c‖ * ρ ^ m.natAbs) (fun θ => c * cexp ((m:ℂ) * θ * I)) :=
  ⟨Unit, fun _ => c, fun _ => m, (hasSum_fintype _).summable, by simp, fun θ => by simpa using hasSum_fintype (fun _ : Unit => c * cexp ((m:ℂ) * θ * I))⟩
theorem Wn.zero : Wn ρ 0 (fun _ => 0) := ⟨Empty, Empty.elim, Empty.elim, summable_empty, by simp, fun θ => hasSum_empty⟩
theorem Wn.add (hf : Wn ρ M f) (hg : Wn ρ N g) : Wn ρ (M + N) (fun θ => f θ + g θ) := by
  obtain ⟨ι, c, m, a, b, d⟩ := hf; obtain ⟨κ, c', m', a', b', d'⟩ := hg
  have h1 : HasSum (fun i : ι ⊕ κ => ‖Sum.elim c c' i‖ * ρ ^ (Sum.elim m m' i).natAbs)
      (∑' i, ‖c i‖ * ρ ^ (m i).natAbs + ∑' i, ‖c' i‖ * ρ ^ (m' i).natAbs) := HasSum.sum (a.hasSum) (a'.hasSum)
  exact ⟨ι ⊕ κ, Sum.elim c c', Sum.elim m m', h1.summable, by rw [h1.tsum_eq]; linarith, fun θ => HasSum.sum (d θ) (d' θ)⟩
theorem Wn.smul (z : ℂ) (hf : Wn ρ M f) : Wn ρ (‖z‖ * M) (fun θ => z * f θ) := by
  obtain ⟨ι, c, m, a, b, d⟩ := hf
  refine ⟨ι, fun i => z * c i, m, ?_, ?_, fun θ => ?_⟩
  · simpa [mul_assoc] using a.mul_left ‖z‖
  · simp only [norm_mul, mul_assoc]; rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left b (norm_nonneg _)
  · simpa [mul_assoc] using (d θ).mul_left z
theorem prod_hasSum {ι κ : Type} {u : ι → ℂ} {v : κ → ℂ} {a b : ℂ} (hu : HasSum u a) (hv : HasSum v b)
    (su : Summable fun i => ‖u i‖) (sv : Summable fun i => ‖v i‖) : HasSum (fun p : ι × κ => u p.1 * v p.2) (a * b) :=
  hu.mul hv (summable_mul_of_summable_norm su sv)
theorem Wn.mul (hρ : 1 ≤ ρ) (hf : Wn ρ M f) (hg : Wn ρ N g) : Wn ρ (M * N) (fun θ => f θ * g θ) := by
  have hM := hf.nonneg hρ
  obtain ⟨ι, c, m, a, b, d⟩ := hf; obtain ⟨κ, c', m', a', b', d'⟩ := hg
  have r0 : 0 ≤ ρ := by linarith
  have n1 : ∀ i, 0 ≤ ‖c i‖ * ρ ^ (m i).natAbs := fun i => by positivity
  have n2 : ∀ i, 0 ≤ ‖c' i‖ * ρ ^ (m' i).natAbs := fun i => by positivity
  have hp := a.mul_of_nonneg a' n1 n2
  have hle : ∀ p : ι × κ, ‖c p.1 * c' p.2‖ * ρ ^ (m p.1 + m' p.2).natAbs ≤ (‖c p.1‖ * ρ ^ (m p.1).natAbs) * (‖c' p.2‖ * ρ ^ (m' p.2).natAbs) := by
    intro p
    have : ρ ^ (m p.1 + m' p.2).natAbs ≤ ρ ^ (m p.1).natAbs * ρ ^ (m' p.2).natAbs := by
      rw [← pow_add]; exact pow_le_pow_right₀ hρ (Int.natAbs_add_le _ _)
    rw [norm_mul]
    calc _ ≤ ‖c p.1‖ * ‖c' p.2‖ * (ρ ^ (m p.1).natAbs * ρ ^ (m' p.2).natAbs) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have hs := Summable.of_nonneg_of_le (fun p => by positivity) hle hp
  refine ⟨ι × κ, fun p => c p.1 * c' p.2, fun p => m p.1 + m' p.2, hs, ?_, fun θ => ?_⟩
  · refine (hs.tsum_le_tsum hle hp).trans ?_
    rw [← a.tsum_mul_tsum a' hp]; exact mul_le_mul b b' (tsum_nonneg n2) hM
  · have w1 : ∀ k : ℤ, (1:ℝ) ≤ ρ ^ k.natAbs := fun k => one_le_pow₀ hρ
    have s1 : Summable (fun i => ‖c i * cexp ((m i : ℂ) * θ * I)‖) := by
      refine Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => ?_) a
      rw [norm_mul, norm_e, mul_one]; exact le_mul_of_one_le_right (norm_nonneg _) (w1 _)
    have s2 : Summable (fun i => ‖c' i * cexp ((m' i : ℂ) * θ * I)‖) := by
      refine Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => ?_) a'
      rw [norm_mul, norm_e, mul_one]; exact le_mul_of_one_le_right (norm_nonneg _) (w1 _)
    have h := prod_hasSum (d θ) (d' θ) s1 s2
    have e : (fun p : ι × κ => c p.1 * c' p.2 * cexp (((m p.1 + m' p.2 : ℤ) : ℂ) * θ * I))
        = fun p : ι × κ => (c p.1 * cexp ((m p.1 : ℂ) * θ * I)) * (c' p.2 * cexp ((m' p.2 : ℂ) * θ * I)) := by
      funext p
      rw [show ((m p.1 + m' p.2 : ℤ) : ℂ) * θ * I = (m p.1:ℂ) * θ * I + (m' p.2:ℂ) * θ * I by push_cast; ring, Complex.exp_add]; ring
    show HasSum (fun p : ι × κ => c p.1 * c' p.2 * cexp (((m p.1 + m' p.2 : ℤ) : ℂ) * θ * I)) (f θ * g θ)
    rw [e]; exact h
theorem Wn.pow (hρ : 1 ≤ ρ) (hf : Wn ρ M f) (k : ℕ) : Wn ρ (M ^ k) (fun θ => f θ ^ k) := by
  induction k with
  | zero => simpa using Wn.single (ρ := ρ) 1 0
  | succ k ih => simpa only [pow_succ] using ih.mul hρ hf
theorem Wn.tsum (hρ : 1 ≤ ρ) {F : ℕ → ℝ → ℂ} {B : ℕ → ℝ} (h : ∀ j, Wn ρ (B j) (F j)) (hB : Summable B) :
    Wn ρ (∑' j, B j) (fun θ => ∑' j, F j θ) := by
  choose ι c m a b d using h
  have r0 : 0 ≤ ρ := by linarith
  let C : (Σ j, ι j) → ℂ := fun p => c p.1 p.2
  let K : (Σ j, ι j) → ℤ := fun p => m p.1 p.2
  have hin : Summable (fun j => ∑' i, ‖c j i‖ * ρ ^ (m j i).natAbs) :=
    Summable.of_nonneg_of_le (fun j => tsum_nonneg fun i => by positivity) b hB
  have hs : Summable (fun p => ‖C p‖ * ρ ^ (K p).natAbs) :=
    (summable_sigma_of_nonneg (fun p => by positivity)).2 ⟨a, hin⟩
  refine ⟨_, C, K, hs, ?_, fun θ => ?_⟩
  · rw [hs.tsum_sigma' a]; exact hin.tsum_le_tsum b hB
  · have s1 : Summable (fun p => C p * cexp ((K p : ℂ) * θ * I)) := by
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => ?_) hs)
      rw [norm_mul, norm_e, mul_one]; exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hρ)
    have e := s1.tsum_sigma' (fun j => (d j θ).summable)
    have e2 : ∑' j, F j θ = ∑' p, C p * cexp ((K p : ℂ) * θ * I) := by
      rw [e]; exact tsum_congr fun j => (d j θ).tsum_eq.symm
    show HasSum _ (∑' j, F j θ)
    rw [e2]; exact s1.hasSum

/-- the part of sinh beyond degree 13 is tiny -/
theorem Wn.sinh_tail (hρ : 1 ≤ ρ) (hf : Wn ρ M f) (hM : M ≤ 21/20) :
    Wn ρ (2/10^12) (fun θ => Complex.sinh (f θ) - ∑ k ∈ range 7, f θ ^ (2*k+1) / ((2*k+1).factorial : ℂ)) := by
  have M0 := hf.nonneg hρ
  have hj : ∀ j : ℕ, Wn ρ ((M ^ (2*(j+7)+1)) / (2*(j+7)+1).factorial) (fun θ => f θ ^ (2*(j+7)+1) / ((2*(j+7)+1).factorial : ℂ)) := by
    intro j
    have h := (hf.pow hρ (2*(j+7)+1)).smul (((2*(j+7)+1).factorial : ℂ)⁻¹)
    refine (h.mono (le_of_eq ?_)).congr fun θ => by rw [div_eq_inv_mul]
    rw [norm_inv, Complex.norm_natCast, div_eq_inv_mul]
  have hb : ∀ j : ℕ, (M ^ (2*(j+7)+1)) / (2*(j+7)+1).factorial ≤ (19/10^13) * (1/200 : ℝ)^j := by
    intro j
    have hfac : ((15).factorial : ℝ) * 16^(2*j) ≤ (2*(j+7)+1).factorial := by
      have := Nat.factorial_mul_pow_le_factorial (m := 15) (n := 2*j)
      rw [show 2*(j+7)+1 = 15 + 2*j by ring]; exact_mod_cast this
    have hM1 : M ^ (2*(j+7)+1) ≤ (21/20)^15 * ((21/20)^2)^j := by
      rw [← pow_mul, ← pow_add, show 15 + 2*j = 2*(j+7)+1 by ring]; exact pow_le_pow_left₀ M0 hM _
    calc _ ≤ ((21/20)^15 * ((21/20)^2)^j) / (((15).factorial : ℝ) * 16^(2*j)) := by
            apply div_le_div₀ (by positivity) hM1 (by positivity) hfac
      _ = ((21/20)^15 / ((15).factorial : ℝ)) * (((21/20)^2/256)^j) := by
            have h16 : (16:ℝ)^(2*j) = 256^j := by rw [pow_mul]; norm_num
            rw [h16, mul_div_mul_comm, ← div_pow ((21/20:ℝ)^2)]
      _ ≤ _ := by
            apply mul_le_mul _ _ (by positivity) (by norm_num)
            · norm_num [Nat.factorial]
            · apply pow_le_pow_left₀ (by norm_num); norm_num
  have hg : Summable (fun j : ℕ => (19/10^13) * (1/200 : ℝ)^j) := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hB : Summable (fun j : ℕ => (M ^ (2*(j+7)+1)) / ((2*(j+7)+1).factorial : ℝ)) := Summable.of_nonneg_of_le (fun j => by positivity) hb hg
  refine ((Wn.tsum hρ hj hB).mono ?_).congr fun θ => ?_
  · refine (hB.tsum_le_tsum hb hg).trans ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  · have hs := Complex.hasSum_sinh (f θ)
    have := hs.summable.sum_add_tsum_nat_add 7
    rw [hs.tsum_eq] at this; rw [← this]; ring
end SineSum.W
#print axioms SineSum.W.Wn.sinh_tail
