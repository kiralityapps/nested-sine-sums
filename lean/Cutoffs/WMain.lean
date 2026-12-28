import Cutoffs.Steps0
import Cutoffs.Steps1
import Cutoffs.Steps2
import Cutoffs.Steps3
open Complex
namespace SineSum.W
theorem base : Rep (-69) A1 0 (fun θ => I * ((Real.sin^[1] θ : ℝ) : ℂ)) := by
  refine ((Wn.zero (ρ := ρ)).mono (by simp)).congr fun θ => ?_
  have h : tp (-69) A1 θ = (D:ℂ) / 2 * (e 1 θ - e (-1) θ) := by
    simp only [A1, tp]; norm_num [D]; ring
  have hDc : (D:ℂ) ≠ 0 := by exact_mod_cast D_pos.ne'
  have e1 : e 1 θ = cexp (θ * I) := by unfold e; congr 1; push_cast; ring
  have e2 : e (-1) θ = cexp (-θ * I) := by unfold e; congr 1; push_cast; ring
  have hs : I * ((Real.sin θ : ℝ) : ℂ) = (cexp (θ * I) - cexp (-θ * I)) / 2 := by
    rw [Complex.ofReal_sin, Complex.sin]
    linear_combination ((cexp (-θ * I) - cexp (θ * I)) / 2) * I_sq
  show (0:ℂ) = I * ((Real.sin θ : ℝ) : ℂ) - tp (-69) A1 θ / D
  rw [h, e1, e2, hs]; field_simp; ring
theorem sinh_step (r : ℕ) (θ : ℝ) : Complex.sinh (I * ((Real.sin^[r] θ : ℝ) : ℂ)) = I * ((Real.sin^[r+1] θ : ℝ) : ℂ) := by
  rw [Function.iterate_succ_apply', mul_comm, Complex.sinh_mul_I, Complex.ofReal_sin, mul_comm]
theorem w1 : Rep (-69) A1 0 (fun θ => I * ((Real.sin^[1] θ : ℝ) : ℂ)) := base
theorem w2 : Rep (-69) A2 2305851 (fun θ => I * ((Real.sin^[2] θ : ℝ) : ℂ)) := Wn.congr (s1 w1) fun θ => by simp only [sinh_step]
theorem w3 : Rep (-69) A3 5344247 (fun θ => I * ((Real.sin^[3] θ : ℝ) : ℂ)) := Wn.congr (s2 w2) fun θ => by simp only [sinh_step]
theorem w4 : Rep (-69) A4 9145314 (fun θ => I * ((Real.sin^[4] θ : ℝ) : ℂ)) := Wn.congr (s3 w3) fun θ => by simp only [sinh_step]
theorem w5 : Rep (-69) A5 13762161 (fun θ => I * ((Real.sin^[5] θ : ℝ) : ℂ)) := Wn.congr (s4 w4) fun θ => by simp only [sinh_step]
theorem w6 : Rep (-69) A6 19260677 (fun θ => I * ((Real.sin^[6] θ : ℝ) : ℂ)) := Wn.congr (s5 w5) fun θ => by simp only [sinh_step]
theorem w7 : Rep (-69) A7 25716179 (fun θ => I * ((Real.sin^[7] θ : ℝ) : ℂ)) := Wn.congr (s6 w6) fun θ => by simp only [sinh_step]
theorem w8 : Rep (-69) A8 33212038 (fun θ => I * ((Real.sin^[8] θ : ℝ) : ℂ)) := Wn.congr (s7 w7) fun θ => by simp only [sinh_step]
theorem w9 : Rep (-69) A9 41839173 (fun θ => I * ((Real.sin^[9] θ : ℝ) : ℂ)) := Wn.congr (s8 w8) fun θ => by simp only [sinh_step]
theorem w10 : Rep (-69) A10 51695832 (fun θ => I * ((Real.sin^[10] θ : ℝ) : ℂ)) := Wn.congr (s9 w9) fun θ => by simp only [sinh_step]
theorem w11 : Rep (-69) A11 62887605 (fun θ => I * ((Real.sin^[11] θ : ℝ) : ℂ)) := Wn.congr (s10 w10) fun θ => by simp only [sinh_step]
theorem w12 : Rep (-69) A12 75527566 (fun θ => I * ((Real.sin^[12] θ : ℝ) : ℂ)) := Wn.congr (s11 w11) fun θ => by simp only [sinh_step]
theorem w13 : Rep (-69) A13 89736534 (fun θ => I * ((Real.sin^[13] θ : ℝ) : ℂ)) := Wn.congr (s12 w12) fun θ => by simp only [sinh_step]
theorem w14 : Rep (-69) A14 105643576 (fun θ => I * ((Real.sin^[14] θ : ℝ) : ℂ)) := Wn.congr (s13 w13) fun θ => by simp only [sinh_step]
theorem w15 : Rep (-69) A15 123386754 (fun θ => I * ((Real.sin^[15] θ : ℝ) : ℂ)) := Wn.congr (s14 w14) fun θ => by simp only [sinh_step]
theorem w16 : Rep (-69) A16 143114808 (fun θ => I * ((Real.sin^[16] θ : ℝ) : ℂ)) := Wn.congr (s15 w15) fun θ => by simp only [sinh_step]
theorem w17 : Rep (-69) A17 164990157 (fun θ => I * ((Real.sin^[17] θ : ℝ) : ℂ)) := Wn.congr (s16 w16) fun θ => by simp only [sinh_step]
theorem w18 : Rep (-69) A18 189194363 (fun θ => I * ((Real.sin^[18] θ : ℝ) : ℂ)) := Wn.congr (s17 w17) fun θ => by simp only [sinh_step]
theorem w19 : Rep (-69) A19 215937217 (fun θ => I * ((Real.sin^[19] θ : ℝ) : ℂ)) := Wn.congr (s18 w18) fun θ => by simp only [sinh_step]
theorem w20 : Rep (-69) A20 245471098 (fun θ => I * ((Real.sin^[20] θ : ℝ) : ℂ)) := Wn.congr (s19 w19) fun θ => by simp only [sinh_step]
theorem w21 : Rep (-69) A21 278112556 (fun θ => I * ((Real.sin^[21] θ : ℝ) : ℂ)) := Wn.congr (s20 w20) fun θ => by simp only [sinh_step]
theorem w22 : Rep (-69) A22 314273197 (fun θ => I * ((Real.sin^[22] θ : ℝ) : ℂ)) := Wn.congr (s21 w21) fun θ => by simp only [sinh_step]
theorem w23 : Rep (-69) A23 354502219 (fun θ => I * ((Real.sin^[23] θ : ℝ) : ℂ)) := Wn.congr (s22 w22) fun θ => by simp only [sinh_step]
theorem w24 : Rep (-69) A24 399542754 (fun θ => I * ((Real.sin^[24] θ : ℝ) : ℂ)) := Wn.congr (s23 w23) fun θ => by simp only [sinh_step]
theorem w25 : Rep (-69) A25 450404590 (fun θ => I * ((Real.sin^[25] θ : ℝ) : ℂ)) := Wn.congr (s24 w24) fun θ => by simp only [sinh_step]
theorem w26 : Rep (-69) A26 508455190 (fun θ => I * ((Real.sin^[26] θ : ℝ) : ℂ)) := Wn.congr (s25 w25) fun θ => by simp only [sinh_step]
theorem w27 : Rep (-69) A27 575531267 (fun θ => I * ((Real.sin^[27] θ : ℝ) : ℂ)) := Wn.congr (s26 w26) fun θ => by simp only [sinh_step]
theorem w28 : Rep (-69) A28 654072573 (fun θ => I * ((Real.sin^[28] θ : ℝ) : ℂ)) := Wn.congr (s27 w27) fun θ => by simp only [sinh_step]
theorem w29 : Rep (-69) A29 747279462 (fun θ => I * ((Real.sin^[29] θ : ℝ) : ℂ)) := Wn.congr (s28 w28) fun θ => by simp only [sinh_step]
theorem w30 : Rep (-69) A30 859295546 (fun θ => I * ((Real.sin^[30] θ : ℝ) : ℂ)) := Wn.congr (s29 w29) fun θ => by simp only [sinh_step]
theorem w31 : Rep (-69) A31 995416392 (fun θ => I * ((Real.sin^[31] θ : ℝ) : ℂ)) := Wn.congr (s30 w30) fun θ => by simp only [sinh_step]
theorem w32 : Rep (-69) A32 1162324784 (fun θ => I * ((Real.sin^[32] θ : ℝ) : ℂ)) := Wn.congr (s31 w31) fun θ => by simp only [sinh_step]
theorem w33 : Rep (-69) A33 1368353169 (fun θ => I * ((Real.sin^[33] θ : ℝ) : ℂ)) := Wn.congr (s32 w32) fun θ => by simp only [sinh_step]
theorem w34 : Rep (-69) A34 1623773268 (fun θ => I * ((Real.sin^[34] θ : ℝ) : ℂ)) := Wn.congr (s33 w33) fun θ => by simp only [sinh_step]
theorem w35 : Rep (-69) A35 1941112783 (fun θ => I * ((Real.sin^[35] θ : ℝ) : ℂ)) := Wn.congr (s34 w34) fun θ => by simp only [sinh_step]
theorem w36 : Rep (-69) A36 2335498747 (fun θ => I * ((Real.sin^[36] θ : ℝ) : ℂ)) := Wn.congr (s35 w35) fun θ => by simp only [sinh_step]
end SineSum.W
#print axioms SineSum.W.w36
