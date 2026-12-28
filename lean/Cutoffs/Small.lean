import Cutoffs.NestFail
/-! Small n: cells in t = tan(x/2). At a rational t the numbers sin(k·2arctan t) are exact fractions. -/
open Real Finset
namespace SineSum.Small
open SineSum.Nest (P upS loS upS_spec loS_spec P_pos)
abbrev Ent := Bool × ℕ × ℕ
def stepE (e : Ent) : Ent := (e.1, loS e.2.1, upS e.2.2)
def stepL : List Ent → List Ent
  | [] => []
  | e :: L => stepE e :: stepL L
def term (e : Ent) (k : ℕ) : ℤ := if e.1 then -((e.2.2 / k + 1 : ℕ) : ℤ) else ((e.2.1 / k : ℕ) : ℤ)
def sumOK (h : ℕ) : ℤ → ℕ → List Ent → Bool
  | _, _, [] => true
  | a, k, e :: L => decide (((k*h : ℕ) : ℤ) < a + term e k) && sumOK h (a + term e k) (k+1) L
def rows (h : ℕ) : ℕ → List Ent → Bool
  | 0, _ => true
  | r+1, L => sumOK h 0 1 L && rows h r (stepL L)
def ent (B : ℤ) (D : ℕ) : Ent := (decide (B < 0), B.natAbs * P / D, min P (B.natAbs * P / D + 1))
def gen (a b : ℤ) (d : ℕ) : ℕ → ℤ → ℤ → ℕ → List Ent
  | 0, _, _, _ => []
  | n+1, A, B, D => ent B D :: gen a b d n (A*a - B*b) (B*a + A*b) (D*d)
def NN : ℕ := 30
def q : ℕ := 4096
def cell (p0 p1 : ℕ) : Bool :=
  let p := p0 + p1
  let a : ℤ := ((2*q)^2 : ℕ) - (p^2 : ℕ)
  let b : ℤ := (2*p*(2*q) : ℕ)
  let d : ℕ := (2*q)^2 + p^2
  rows ((p1 - p0) * q * P / (q^2 + p0^2) + 1) 36 (gen a b d NN a b d)
def cells : ℕ → List ℕ → Bool
  | _, [] => true
  | p0, p1 :: L => cell p0 p1 && cells p1 L

def Spec (e : Ent) (y : ℝ) : Prop :=
  e.2.2 ≤ P ∧ ∃ z : ℝ, 0 ≤ z ∧ (e.2.1 : ℝ) / P ≤ z ∧ z ≤ (e.2.2 : ℝ) / P ∧ y = if e.1 then -z else z
theorem upS_le (X : ℕ) : upS X ≤ P := by unfold upS; exact Nat.min_le_left _ _
theorem Spec.step {e : Ent} {y : ℝ} (h : Spec e y) : Spec (stepE e) (sin y) := by
  obtain ⟨s, l, u⟩ := e
  obtain ⟨hu, z, z0, zl, zu, hy⟩ := h
  have z1 : z ≤ 1 := zu.trans (by rw [div_le_one P_pos]; exact_mod_cast hu)
  have a1 := upS_le u
  have a2 := loS_spec zl z1
  have a3 := upS_spec z0 zu hu
  have a4 : 0 ≤ sin z := sin_nonneg_of_nonneg_of_le_pi z0 (by linarith [pi_gt_three])
  have a5 : sin y = if s then -sin z else sin z := by
    rw [hy]; cases s <;> simp
  unfold Spec stepE
  exact ⟨a1, sin z, a4, a2, a3, a5⟩
def LS (y : ℕ → ℝ) : ℕ → List Ent → Prop
  | _, [] => True
  | k, e :: L => Spec e (y k) ∧ LS y (k+1) L
theorem LS.step {y : ℕ → ℝ} : ∀ {L : List Ent} {k : ℕ}, LS y k L → LS (fun j => sin (y j)) k (stepL L)
  | [], _, _ => trivial
  | _ :: _, _, h => ⟨h.1.step, LS.step h.2⟩
theorem stepL_len : ∀ L, (stepL L).length = L.length
  | [] => rfl
  | _ :: L => by simp [stepL, stepL_len L]
theorem term_le {e : Ent} {y : ℝ} {k : ℕ} (hk : 0 < k) (h : Spec e y) : (term e k : ℝ) / P ≤ y / k := by
  obtain ⟨hu, z, z0, zl, zu, rfl⟩ := h
  have hP := P_pos
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  rw [div_le_iff₀ hP] at zl; rw [le_div_iff₀ hP] at zu
  rw [div_le_div_iff₀ hP hk']
  unfold term; split_ifs
  · have h2 : (e.2.2 : ℝ) < k * ((e.2.2 / k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_mul_div_succ e.2.2 hk
    rw [Int.cast_neg, Int.cast_natCast]; nlinarith
  · have h2 : (((e.2.1 / k : ℕ) : ℝ)) * k ≤ e.2.1 := by exact_mod_cast Nat.div_mul_le_self e.2.1 k
    rw [Int.cast_natCast]; nlinarith
theorem sumOK_spec {h : ℕ} {y : ℕ → ℝ} : ∀ (L : List Ent) (a : ℤ) (k : ℕ), sumOK h a (k+1) L = true → LS y (k+1) L →
    (a:ℝ)/P ≤ ∑ j ∈ Icc 1 k, y j / j → ∀ n, k < n → n ≤ k + L.length → (n*h : ℝ)/P < ∑ j ∈ Icc 1 n, y j / j
  | [], a, k, _, _, _, n, h1, h2 => by simp at h2; omega
  | e :: L, a, k, hs, hl, ha, n, h1, h2 => by
    simp only [sumOK, Bool.and_eq_true, decide_eq_true_eq] at hs
    have ht := term_le (Nat.succ_pos k) hl.1
    have ha' : ((a + term e (k+1) : ℤ) : ℝ)/P ≤ ∑ j ∈ Icc 1 (k+1), y j / j := by
      rw [Finset.sum_Icc_succ_top (by omega)]; push_cast at ht ⊢; rw [add_div]; linarith
    rcases Nat.lt_or_ge (k+1) n with h3 | h3
    · exact sumOK_spec L _ (k+1) hs.2 hl.2 ha' n h3 (by simp at h2; omega)
    · obtain rfl : n = k+1 := by omega
      refine lt_of_lt_of_le ?_ ha'
      have h4 : (((k+1)*h : ℕ) : ℝ) < ((a + term e (k+1) : ℤ) : ℝ) := by exact_mod_cast hs.1
      push_cast at h4 ⊢; exact div_lt_div_of_pos_right h4 P_pos
theorem rows_spec {h : ℕ} : ∀ (R : ℕ) (L : List Ent) (y : ℕ → ℝ), rows h R L = true → LS y 1 L →
    ∀ r < R, ∀ n : ℕ, 0 < n → n ≤ L.length → (n*h : ℝ)/P < ∑ j ∈ Icc 1 n, sin^[r] (y j) / j
  | 0, _, _, _, _, r, hr, _, _, _ => by omega
  | R+1, L, y, hs, hl, r, hr, n, h1, h2 => by
    simp only [rows, Bool.and_eq_true] at hs
    cases r with
    | zero => simpa using sumOK_spec L 0 0 hs.1 hl (by simp) n h1 (by omega)
    | succ r => simpa only [Function.iterate_succ_apply] using
        rows_spec R (stepL L) _ hs.2 hl.step r (by omega) n h1 (by rw [stepL_len]; exact h2)
theorem ent_spec {B : ℤ} {D : ℕ} {y : ℝ} (hD : 0 < D) (h : (B:ℝ) = D * y) (hy : |y| ≤ 1) : Spec (ent B D) y := by
  have hP := P_pos
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  have habs : ((B.natAbs : ℕ) : ℝ) = D * |y| := by
    rw [Nat.cast_natAbs, Int.cast_abs, h, abs_mul, abs_of_pos hD']
  refine ⟨Nat.min_le_left _ _, |y|, abs_nonneg _, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hP]
    have : ((B.natAbs * P / D : ℕ) : ℝ) ≤ ((B.natAbs * P : ℕ) : ℝ) / D := Nat.cast_div_le
    refine this.trans (le_of_eq ?_); push_cast [habs]; field_simp
  · rw [le_div_iff₀ hP]; simp only [ent]; rw [Nat.cast_min]
    refine le_min (by nlinarith) ?_
    have : ((B.natAbs * P : ℕ) : ℝ) < D * ((B.natAbs * P / D + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_mul_div_succ _ hD
    rw [Nat.cast_mul, habs] at this
    have h3 : (D:ℝ) * (|y| * P) < D * ((B.natAbs * P / D + 1 : ℕ) : ℝ) := by linarith
    exact (lt_of_mul_lt_mul_left h3 hD'.le).le
  · simp only [ent]
    by_cases hB : B < 0
    · have : y < 0 := by
        have : (B:ℝ) < 0 := by exact_mod_cast hB
        rw [h] at this; exact (mul_neg_iff.1 this).elim (fun h => h.2) (fun h => absurd h.1 (by linarith))
      simp [hB, abs_of_neg this]
    · have : 0 ≤ y := by
        have : (0:ℝ) ≤ B := by exact_mod_cast not_lt.1 hB
        rw [h] at this; exact nonneg_of_mul_nonneg_right this hD'
      simp [hB, abs_of_nonneg this]
theorem gen_spec {a b : ℤ} {d : ℕ} {c : ℝ} (hd : 0 < d) (ha : (a:ℝ) = d * cos c) (hb : (b:ℝ) = d * sin c) :
    ∀ (n k : ℕ) (A B : ℤ) (D : ℕ), 0 < D → (A:ℝ) = D * cos (k*c) → (B:ℝ) = D * sin (k*c) → LS (fun j => sin (j*c)) k (gen a b d n A B D)
  | 0, _, _, _, _, _, _, _ => trivial
  | n+1, k, A, B, D, hD, hA, hB => by
    refine ⟨ent_spec hD hB (abs_sin_le_one _), gen_spec hd ha hb n (k+1) _ _ _ (Nat.mul_pos hD hd) ?_ ?_⟩
    · push_cast; rw [hA, hB, ha, hb, add_mul, one_mul, cos_add]; ring
    · push_cast; rw [hA, hB, ha, hb, add_mul, one_mul, sin_add]; ring
theorem gen_len (a b d) : ∀ n A B D, (gen a b d n A B D).length = n
  | 0, _, _, _ => rfl
  | n+1, _, _, _ => by simp [gen, gen_len a b d n]
theorem iter_lip (r : ℕ) (u v : ℝ) : |sin^[r] u - sin^[r] v| ≤ |u - v| := by
  induction r generalizing u v with
  | zero => simp
  | succ r ih => simp only [Function.iterate_succ_apply]; exact (ih _ _).trans (abs_sin_sub_sin_le _ _)
theorem arctan_lip {s u v : ℝ} (hs : 0 ≤ s) (hu : s ≤ u) (huv : u ≤ v) : arctan v - arctan u ≤ (v-u)/(1+s^2) := by
  have h := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Ici s) (f := arctan) (C := 1/(1+s^2)) continuous_arctan.continuousOn
    differentiable_arctan.differentiableOn (fun x hx => by
      rw [interior_Ici] at hx; have hx' : s < x := hx
      rw [Real.deriv_arctan]; apply one_div_le_one_div_of_le (by positivity); nlinarith) u hu v (hu.trans huv) huv
  rw [one_div, inv_mul_eq_div] at h; exact h
theorem cell_eq (p0 p1 : ℕ) : cell p0 p1 = rows ((p1 - p0) * q * P / (q^2 + p0^2) + 1) 36
    (gen (((2*q)^2 : ℕ) - ((p0+p1)^2 : ℕ) : ℤ) ((2*(p0+p1)*(2*q) : ℕ) : ℤ) ((2*q)^2 + (p0+p1)^2) NN
      (((2*q)^2 : ℕ) - ((p0+p1)^2 : ℕ) : ℤ) ((2*(p0+p1)*(2*q) : ℕ) : ℤ) ((2*q)^2 + (p0+p1)^2)) := rfl
theorem NN_eq : NN = 30 := rfl
theorem q_pos : 0 < q := by norm_num [q]
end SineSum.Small
#print axioms SineSum.Small.cell_eq
