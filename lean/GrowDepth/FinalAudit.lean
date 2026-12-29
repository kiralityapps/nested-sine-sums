import GrowDepth.Main
/-! The theorem in library terms only. -/
theorem growing_depth_statement : ∀ (n : ℕ), 1 ≤ n → ∀ x : ℝ, 0 < x → x < Real.pi →
    0 < ∑ k ∈ Finset.Icc 1 n, (Real.sin^[k]) ((k:ℝ) * x) / (k:ℝ) :=
  fun _ hn _ h0 h1 => GrowDepth.growing_depth h0 h1 hn
/-- the first three terms, written out, to show what the sum says -/
example (x : ℝ) : ∑ k ∈ Finset.Icc 1 3, (Real.sin^[k]) ((k:ℝ) * x) / (k:ℝ) =
    Real.sin x + Real.sin (Real.sin (2*x)) / 2 + Real.sin (Real.sin (Real.sin (3*x))) / 3 := by
  simp [Finset.sum_Icc_succ_top]
#print axioms growing_depth_statement
#check @growing_depth_statement
