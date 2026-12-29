import Cutoffs.Small2
import GrowDepth.G3
/-! Growing depth, part 6: exact integer check of one cell x = 2 arctan t, t in [p0/q, p1/q].
`alt = true` checks the sum seen from π (alternating signs). -/
open Real Finset
namespace GrowDepth
open SineSum.Small (Ent stepE term ent gen Spec LS term_le gen_spec gen_len iter_lip arctan_lip)
open SineSum.Nest (P P_pos)
def itE : ℕ → Ent → Ent
  | 0, e => e
  | j+1, e => itE j (stepE e)
def flp (b : Bool) (e : Ent) : Ent := (xor b e.1, e.2.1, e.2.2)
def neg (alt : Bool) (k : ℕ) : Bool := alt && (k % 2 == 0)
def tm (alt : Bool) (e : Ent) (k : ℕ) : ℤ := term (flp (neg alt k) (itE (k-1) e)) k
def chk (alt : Bool) (h n0 τ : ℕ) : ℤ → ℕ → List Ent → Bool
  | a, k, [] => decide ((((k-1)*h + τ : ℕ) : ℤ) < a)
  | a, k, e :: L => (decide (k < n0) || decide (((k*h : ℕ) : ℤ) < a + tm alt e k)) && chk alt h n0 τ (a + tm alt e k) (k+1) L
def cell (alt : Bool) (q n0 τ N p0 p1 : ℕ) : Bool :=
  let p := p0 + p1
  let a : ℤ := ((2*q)^2 : ℕ) - (p^2 : ℕ)
  let b : ℤ := (2*p*(2*q) : ℕ)
  let d : ℕ := (2*q)^2 + p^2
  chk alt ((p1 - p0) * q * P / (q^2 + p0^2) + 1) n0 τ 0 1 (gen a b d N a b d)
def cells (alt : Bool) (q n0 τ N : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | p0, p1 :: L => decide (p0 ≤ p1) && cell alt q n0 τ N p0 p1 && cells alt q n0 τ N p1 L
def last : ℕ → List ℕ → ℕ
  | p0, [] => p0
  | _, p1 :: L => last p1 L
/-- the common form of the two sums -/
noncomputable def sg (alt : Bool) (k : ℕ) : ℝ := if neg alt k then -1 else 1
noncomputable def T (alt : Bool) (n : ℕ) (x : ℝ) : ℝ := ∑ j ∈ Icc 1 n, sg alt j * f j (j*x) / j
theorem T_false (n x) : T false n x = S n x := by unfold T S; exact sum_congr rfl fun k _ => by simp [sg, neg]
theorem T_true (n x) : T true n x = A n x := by
  unfold T A; refine sum_congr rfl fun k _ => ?_
  rcases Nat.even_or_odd k with h | h
  · rw [sg, neg, ite_eq_left (by simp [Nat.even_iff.1 h]), (h.add_one).neg_one_pow]; ring
  · rw [sg, neg, ite_eq_right (by simp [Nat.odd_iff.1 h]), (h.add_one).neg_one_pow]; ring
theorem itE_succ (j : ℕ) (e : Ent) : itE (j+1) e = itE j (stepE e) := by rw [itE]
section
attribute [local irreducible] stepE Spec itE
theorem itE_spec (j : ℕ) : ∀ {e : Ent} {y : ℝ}, Spec e y → Spec (itE j e) (sin^[j] y) := by
  induction j with
  | zero => intro e y h; have e0 : itE 0 e = e := by rw [itE]
            rw [e0]; exact h
  | succ j ih => intro e y h; rw [itE_succ, Function.iterate_succ_apply]; exact ih h.step
end
theorem flp_spec {b : Bool} {e : Ent} {y : ℝ} (h : Spec e y) : Spec (flp b e) ((if b then -1 else 1) * y) := by
  obtain ⟨hu, z, z0, zl, zu, rfl⟩ := h
  refine ⟨hu, z, z0, zl, zu, ?_⟩
  obtain ⟨s, l, u⟩ := e
  cases b <;> cases s <;> simp [flp]
attribute [local irreducible] itE stepE Spec
theorem tm_le {alt : Bool} {e : Ent} {c : ℝ} {k : ℕ} (hk : 0 < k) (h : Spec e (sin (k*c))) : (tm alt e k : ℝ) / P ≤ sg alt k * f k (k*c) / k := by
  have e1 : sin^[k-1] (sin (k*c)) = f k (k*c) := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
    exact (Function.iterate_succ_apply _ _ _).symm
  have := term_le hk (flp_spec (b := neg alt k) (itE_spec (k-1) h))
  rw [e1] at this; exact this
theorem T_succ (alt n x) : T alt (n+1) x = T alt n x + sg alt (n+1) * f (n+1) (((n+1:ℕ):ℝ)*x) / ((n+1:ℕ):ℝ) := by
  unfold T; rw [sum_Icc_succ_top (by omega)]
theorem chk_spec {alt : Bool} {h n0 τ : ℕ} {c : ℝ} : ∀ (L : List Ent) (a : ℤ) (k : ℕ), chk alt h n0 τ a (k+1) L = true →
    LS (fun j => sin (j*c)) (k+1) L → (a:ℝ)/P ≤ T alt k c →
    (∀ n, k < n → n ≤ k + L.length → n0 ≤ n → (n*h : ℝ)/P < T alt n c) ∧ (((k + L.length : ℕ):ℝ)*h + τ)/P < T alt (k + L.length) c
  | [], a, k, hs, _, ha => by
    simp only [chk, decide_eq_true_eq, Nat.add_sub_cancel] at hs
    refine ⟨fun n h1 h2 => by simp at h2; omega, lt_of_lt_of_le ?_ ha⟩
    have : (((k*h + τ : ℕ) : ℤ) : ℝ) < (a:ℝ) := by exact_mod_cast hs
    push_cast at this
    simp only [List.length_nil, Nat.add_zero]
    exact div_lt_div_of_pos_right this P_pos
  | e :: L, a, k, hs, hl, ha => by
    simp only [chk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hs
    have ht := tm_le (alt := alt) (Nat.succ_pos k) hl.1
    have ha' : ((a + tm alt e (k+1) : ℤ) : ℝ)/P ≤ T alt (k+1) c := by
      rw [T_succ]; push_cast at ht ⊢; rw [add_div]; linarith
    obtain ⟨i1, i2⟩ := chk_spec L _ (k+1) hs.2 hl.2 ha'
    have el : k + (e :: L).length = k + 1 + L.length := by simp; omega
    rw [el]
    refine ⟨fun n h1 h2 h3 => ?_, i2⟩
    rcases Nat.lt_or_ge (k+1) n with h4 | h4
    · exact i1 n h4 h2 h3
    · obtain rfl : n = k+1 := by omega
      have h5 := hs.1.resolve_left (by omega)
      refine lt_of_lt_of_le ?_ ha'
      have h6 : (((k+1)*h : ℕ) : ℝ) < ((a + tm alt e (k+1) : ℤ) : ℝ) := by exact_mod_cast h5
      push_cast at h6 ⊢; exact div_lt_div_of_pos_right h6 P_pos
theorem T_lip (alt : Bool) (n : ℕ) (x c : ℝ) : T alt n c - T alt n x ≤ n * |x - c| := by
  unfold T; rw [← sum_sub_distrib]
  calc _ ≤ ∑ j ∈ Icc 1 n, |x - c| := by
        apply sum_le_sum; intro j hj
        have hj1 : (0:ℝ) < j := by exact_mod_cast (mem_Icc.1 hj).1
        rw [← sub_div, div_le_iff₀ hj1, ← mul_sub]
        have a := iter_lip j (j*c) (j*x)
        rw [← mul_sub, abs_mul, abs_of_pos hj1, abs_sub_comm c x] at a
        have b : |sg alt j| = 1 := by unfold sg; split_ifs <;> simp
        refine (le_abs_self _).trans ?_
        rw [abs_mul, b, one_mul]; exact a.trans (le_of_eq (mul_comm _ _))
    _ = _ := by simp
theorem cell_eq (alt q n0 τ N p0 p1) : cell alt q n0 τ N p0 p1 = chk alt ((p1 - p0) * q * P / (q^2 + p0^2) + 1) n0 τ 0 1
    (gen (((2*q)^2 : ℕ) - ((p0+p1)^2 : ℕ) : ℤ) ((2*(p0+p1)*(2*q) : ℕ) : ℤ) ((2*q)^2 + (p0+p1)^2) N
      (((2*q)^2 : ℕ) - ((p0+p1)^2 : ℕ) : ℤ) ((2*(p0+p1)*(2*q) : ℕ) : ℤ) ((2*q)^2 + (p0+p1)^2)) := rfl
attribute [local irreducible] chk gen cell LS
theorem cell_spec {alt : Bool} {q n0 τ N p0 p1 : ℕ} (hq0 : 0 < q) (hc : cell alt q n0 τ N p0 p1 = true) {t : ℝ} (h0 : (p0:ℝ)/q ≤ t) (h1 : t ≤ (p1:ℝ)/q) :
    (∀ n, 0 < n → n ≤ N → n0 ≤ n → 0 < T alt n (2*arctan t)) ∧ (τ:ℝ)/P < T alt N (2*arctan t) := by
  have hP := P_pos
  have hq : (0:ℝ) < q := by exact_mod_cast hq0
  have hq2 : 0 < q^2 := pow_pos hq0 2
  rw [cell_eq] at hc
  set s : ℝ := ((p0+p1 : ℕ):ℝ)/(2*q) with hs
  set c : ℝ := 2*arctan s with hcdef
  set d : ℕ := (2*q)^2 + (p0+p1)^2 with hd
  have hd0 : 0 < d := by rw [hd]; have : 0 < (2*q)^2 := pow_pos (Nat.mul_pos (by norm_num) hq0) 2
                         omega
  have hdR : (0:ℝ) < d := by exact_mod_cast hd0
  have hsq : (0:ℝ) < 1+s^2 := by positivity
  have hdt : (d:ℝ) = (2*q)^2 * (1+s^2) := by rw [hd, hs]; push_cast; field_simp
  have hcos : cos c = (1-s^2)/(1+s^2) := by
    rw [hcdef, cos_two_mul, Real.cos_sq_arctan]; field_simp; ring
  have hsin : sin c = 2*s/(1+s^2) := by
    have h := Real.cos_sq_arctan s
    rw [hcdef, sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    have hs := Real.sq_sqrt hsq.le
    have hs0 : 0 < √(1+s^2) := Real.sqrt_pos.2 hsq
    field_simp; rw [hs]
  have ha : ((((2*q)^2 : ℕ) - ((p0+p1)^2 : ℕ) : ℤ) : ℝ) = d * cos c := by
    rw [hcos, hdt, hs]; push_cast; field_simp
  have hb : (((2*(p0+p1)*(2*q) : ℕ) : ℤ) : ℝ) = d * sin c := by
    rw [hsin, hdt, hs]; push_cast; field_simp
  have hg := gen_spec hd0 ha hb N 1 _ _ d hd0 (by rw [Nat.cast_one, one_mul]; exact ha) (by rw [Nat.cast_one, one_mul]; exact hb)
  obtain ⟨m1, m2⟩ := chk_spec _ 0 0 hc hg (by simp [T])
  rw [gen_len, Nat.zero_add] at m1 m2
  set h : ℕ := (p1 - p0) * q * P / (q^2 + p0^2) + 1 with hh
  have hle : (p0:ℝ) ≤ p1 := by
    have := h0.trans h1; rwa [div_le_div_iff_of_pos_right hq] at this
  have hs0 : (0:ℝ) ≤ (p0:ℝ)/q := by positivity
  have hτ0 : (p0:ℝ)/q ≤ s := by rw [hs, div_le_div_iff₀ hq (by positivity)]; push_cast; nlinarith
  have hw : |t - s| ≤ ((p1:ℝ)-p0)/(2*q) := by
    have e1 : (p0:ℝ)/q = s - ((p1:ℝ)-p0)/(2*q) := by rw [hs]; push_cast; field_simp; ring
    have e2 : (p1:ℝ)/q = s + ((p1:ℝ)-p0)/(2*q) := by rw [hs]; push_cast; field_simp; ring
    rw [abs_le]; constructor <;> linarith
  have hx : |2*arctan t - c| ≤ (h:ℝ)/P := by
    have key : |arctan t - arctan s| ≤ |t-s|/(1+((p0:ℝ)/q)^2) := by
      rcases le_total t s with hh1 | hh1
      · have := arctan_lip hs0 h0 hh1
        rw [abs_of_nonpos (by linarith [Real.arctan_strictMono.monotone hh1]), abs_of_nonpos (by linarith)]
        simpa using this
      · have := arctan_lip hs0 hτ0 hh1
        rw [abs_of_nonneg (by linarith [Real.arctan_strictMono.monotone hh1]), abs_of_nonneg (by linarith)]; exact this
    have k2 : |2*arctan t - c| = 2*|arctan t - arctan s| := by
      rw [hcdef, ← mul_sub, abs_mul]; norm_num
    have k3 : |t-s|/(1+((p0:ℝ)/q)^2) ≤ (((p1:ℝ)-p0)/(2*q))/(1+((p0:ℝ)/q)^2) := by gcongr
    have k4 : (((p1 - p0) * q * P : ℕ) : ℝ) < ((q^2+p0^2 : ℕ):ℝ) * h := by
      rw [hh]; exact_mod_cast Nat.lt_mul_div_succ _ (by omega)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by exact_mod_cast hle)] at k4
    rw [k2, le_div_iff₀ hP]
    have k5 : 2*((((p1:ℝ)-p0)/(2*q))/(1+((p0:ℝ)/q)^2)) * P = ((p1:ℝ)-p0)*q*P/((q^2+p0^2 : ℕ):ℝ) := by push_cast; field_simp
    have k6 : ((p1:ℝ)-p0)*q*P/((q^2+p0^2 : ℕ):ℝ) ≤ h := by
      rw [div_le_iff₀ (by push_cast; positivity)]; linarith
    calc 2*|arctan t - arctan s| * P ≤ 2*((((p1:ℝ)-p0)/(2*q))/(1+((p0:ℝ)/q)^2)) * P := by gcongr; exact key.trans k3
      _ ≤ h := by rw [k5]; exact k6
  have lip : ∀ n : ℕ, T alt n c - T alt n (2*arctan t) ≤ (n*h : ℝ)/P := fun n => by
    refine (T_lip alt n (2*arctan t) c).trans ?_
    rw [mul_div_assoc]; gcongr
  refine ⟨fun n a b e => ?_, ?_⟩
  · linarith [m1 n a b e, lip n]
  · have := lip N; rw [add_div] at m2; linarith
theorem cells_spec {alt : Bool} {q n0 τ N : ℕ} (hq0 : 0 < q) : ∀ (L : List ℕ) (p0 : ℕ), cells alt q n0 τ N p0 L = true → L ≠ [] → ∀ {t : ℝ}, (p0:ℝ)/q ≤ t →
    t ≤ ((last p0 L : ℕ):ℝ)/q → (∀ n, 0 < n → n ≤ N → n0 ≤ n → 0 < T alt n (2*arctan t)) ∧ (τ:ℝ)/P < T alt N (2*arctan t)
  | [], _, _, hn, _, _, _ => absurd rfl hn
  | p1 :: L, p0, hc, _, t, h0, h1 => by
    simp only [cells, Bool.and_eq_true] at hc
    rcases le_total t ((p1:ℝ)/q) with h | h
    · exact cell_spec hq0 hc.1.2 h0 h
    · by_cases hL : L = []
      · subst hL; exact cell_spec hq0 hc.1.2 h0 h1
      · exact cells_spec hq0 L p1 hc.2 hL h h1
end GrowDepth
#print axioms GrowDepth.cells_spec
