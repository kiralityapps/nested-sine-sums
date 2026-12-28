import Cutoffs.Cutoff
/-! The statement in library terms only: nothing here depends on a definition of ours. -/
theorem final_statement (r : ℕ) (h1 : 1 ≤ r) :
    (∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 < x → x < Real.pi → 0 < ∑ k ∈ Finset.Icc 1 n, Real.sin^[r] ((k:ℝ) * x) / (k:ℝ)) ↔ r ≤ 36 :=
  SineSum.nested_sine_cutoff h1
-- the notation means what we think it means
example (y : ℝ) : Real.sin^[3] y = Real.sin (Real.sin (Real.sin y)) := rfl
example (f : ℕ → ℝ) : ∑ k ∈ Finset.Icc 1 3, f k = f 1 + f 2 + f 3 := by simp [Finset.sum_Icc_succ_top]
#print axioms final_statement
#check @final_statement
