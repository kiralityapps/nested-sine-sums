import Cutoffs.Wiener
/-! Integer wave lists: `tp K A θ = ∑_j A_j e^{i(K+2j)θ}`, with products and tracked errors. -/
open Complex Finset
namespace SineSum.W
noncomputable def e (m : ℤ) (θ : ℝ) : ℂ := cexp ((m:ℂ) * θ * I)
noncomputable def tp : ℤ → List ℤ → ℝ → ℂ
  | _, [], _ => 0
  | K, a :: A, θ => a * e K θ + tp (K+2) A θ
def ladd : List ℤ → List ℤ → List ℤ
  | [], B => B
  | A, [] => A
  | a :: A, b :: B => (a + b) :: ladd A B
def lsmul (k : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: A => (k * a) :: lsmul k A
def lmul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: A, B => ladd (lsmul a B) (0 :: lmul A B)
def pad : ℕ → List ℤ → List ℤ
  | 0, A => A
  | s+1, A => 0 :: pad s A
theorem e_add (m n : ℤ) (θ : ℝ) : e (m+n) θ = e m θ * e n θ := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring
theorem tp_add (A B : List ℤ) : ∀ (K : ℤ) (θ : ℝ), tp K (ladd A B) θ = tp K A θ + tp K B θ := by
  induction A generalizing B with
  | nil => intro K θ; simp [ladd, tp]
  | cons a A ih =>
    intro K θ
    cases B with
    | nil => simp [ladd, tp]
    | cons b B => simp only [ladd, tp, ih]; push_cast; ring
theorem tp_smul (k : ℤ) (A : List ℤ) : ∀ (K : ℤ) (θ : ℝ), tp K (lsmul k A) θ = k * tp K A θ := by
  induction A with
  | nil => intro K θ; simp [lsmul, tp]
  | cons a A ih => intro K θ; simp only [lsmul, tp, ih]; push_cast; ring
theorem tp_shift (A : List ℤ) : ∀ (K L : ℤ) (θ : ℝ), tp (K+L) A θ = e K θ * tp L A θ := by
  induction A with
  | nil => intro K L θ; simp [tp]
  | cons a A ih => intro K L θ; simp only [tp]; rw [show K+L+2 = K+(L+2) by ring, ih, e_add]; ring
theorem tp_mul (A B : List ℤ) : ∀ (K L : ℤ) (θ : ℝ), tp (K+L) (lmul A B) θ = tp K A θ * tp L B θ := by
  induction A with
  | nil => intro K L θ; simp [lmul, tp]
  | cons a A ih =>
    intro K L θ
    simp only [lmul, tp_add, tp_smul, tp]
    rw [show K+L+2 = (K+2)+L by ring, ih, tp_shift]; push_cast; ring
theorem tp_pad (A : List ℤ) (s : ℕ) : ∀ (K : ℤ) (θ : ℝ), tp K (pad s A) θ = tp (K+2*s) A θ := by
  induction s with
  | zero => intro K θ; simp [pad]
  | succ s ih => intro K θ; simp only [pad, tp, ih]; push_cast; rw [show K+2+2*(s:ℤ) = K+2*((s:ℤ)+1) by ring]; ring

/-! integer norm, ρ = 103/100, weights in units 2^-20 -/
noncomputable def ρ : ℝ := 103/100
theorem hρ : 1 ≤ ρ := by unfold ρ; norm_num
def wt (k : ℕ) : ℕ := 1048576 * 103^k / 100^k + 1
theorem wt_ge (k : ℕ) : 1048576 * ρ^k ≤ wt k := by
  have h : (1048576 * 103^k : ℕ) < 100^k * wt k := Nat.lt_mul_div_succ _ (by positivity)
  have h' : (1048576 * 103^k : ℝ) < 100^k * wt k := by exact_mod_cast h
  unfold ρ; rw [div_pow]
  have : (0:ℝ) < 100^k := by positivity
  rw [← mul_div_assoc, div_le_iff₀ this]; linarith
def nI : ℤ → List ℤ → ℕ
  | _, [] => 0
  | K, a :: A => a.natAbs * wt K.natAbs + nI (K+2) A
theorem tp_Wn (A : List ℤ) : ∀ K : ℤ, Wn ρ ((nI K A : ℝ) / 1048576) (tp K A) := by
  induction A with
  | nil => intro K; simpa [nI, tp] using (Wn.zero (ρ := ρ))
  | cons a A ih =>
    intro K
    refine (((Wn.single (ρ := ρ) (a:ℂ) K).add (ih (K+2))).mono ?_).congr fun θ => by simp only [tp, e]
    have h := wt_ge K.natAbs
    have ha : ‖(a:ℂ)‖ = (a.natAbs : ℝ) := by rw [Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]
    rw [ha, show nI K (a :: A) = a.natAbs * wt K.natAbs + nI (K+2) A from rfl]; push_cast
    have : (0:ℝ) ≤ (a.natAbs:ℝ) := by positivity
    have := mul_le_mul_of_nonneg_left h this
    push_cast at this ⊢; rw [add_div]; gcongr
    rw [le_div_iff₀ (by norm_num)]; linarith

def D : ℕ := 1152921504606846976
theorem D_pos : (0:ℝ) < D := by norm_num [D]
/-- `f` equals the wave list `A/D` up to a weighted error `ε/D` -/
def Rep (K : ℤ) (A : List ℤ) (ε : ℕ) (f : ℝ → ℂ) : Prop := Wn ρ ((ε:ℝ)/D) (fun θ => f θ - tp K A θ / D)
def nrm (K : ℤ) (A : List ℤ) : ℕ := nI K A / 1048576 + 1
theorem nrm_ge (K : ℤ) (A : List ℤ) : (nI K A : ℝ) / 1048576 ≤ nrm K A := by
  have h : nI K A < 1048576 * nrm K A := Nat.lt_mul_div_succ _ (by norm_num)
  have h' : (nI K A : ℝ) < 1048576 * nrm K A := by exact_mod_cast h
  rw [div_le_iff₀ (by norm_num)]; linarith
theorem tpD_Wn (K : ℤ) (A : List ℤ) : Wn ρ ((nrm K A : ℝ)/D) (fun θ => tp K A θ / D) := by
  have h := ((tp_Wn A K).mono (nrm_ge K A)).smul ((D:ℂ)⁻¹)
  refine (h.mono (le_of_eq ?_)).congr fun θ => by rw [div_eq_inv_mul]
  rw [norm_inv, Complex.norm_natCast, div_eq_inv_mul]
theorem Rep.wn {K A ε f} (h : Rep K A ε f) : Wn ρ (((ε + nrm K A : ℕ):ℝ)/D) f := by
  refine ((Wn.add h (tpD_Wn K A)).mono (le_of_eq ?_)).congr fun θ => by ring
  push_cast; ring

def rnd (d : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: A => ((2*a + d) / (2*d)) :: rnd d A
def cut (s len : ℕ) (d : ℤ) (P : List ℤ) : List ℤ := rnd d ((P.drop s).take len)
def errI (K : ℤ) (s : ℕ) (d : ℤ) (P C : List ℤ) : ℕ := nrm K (ladd P (pad s (lsmul (-d) C)))
def prodE (na nb ea eb t q : ℕ) : ℕ := (ea*eb + na*eb + ea*nb + t) / (D*q) + 1
/-- product, divided by q, with every error accounted for. `C` is arbitrary. -/
theorem prod_rep {K L : ℤ} {A B C : List ℤ} {ea eb q s : ℕ} {f g : ℝ → ℂ} (hq : 0 < q) (hf : Rep K A ea f) (hg : Rep L B eb g) :
    Rep (K+L+2*s) C (prodE (nrm K A) (nrm L B) ea eb (errI (K+L) s (D*q) (lmul A B) C) q) (fun θ => f θ * g θ / q) := by
  set t := errI (K+L) s (D*q) (lmul A B) C with ht
  have hD := D_pos
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hDc : (D:ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hqc : (q:ℂ) ≠ 0 := by exact_mod_cast hq'.ne'
  have w1 := Wn.mul hρ hf hg
  have w2 := Wn.mul hρ (tpD_Wn K A) hg
  have w3 := Wn.mul hρ hf (tpD_Wn L B)
  have w4 := ((tp_Wn (ladd (lmul A B) (pad s (lsmul (-(D*q)) C))) (K+L)).mono (nrm_ge _ _)).smul (((D:ℂ)*D)⁻¹)
  have w := (((w1.add w2).add w3).add w4).smul ((q:ℂ)⁻¹)
  refine (w.mono ?_).congr fun θ => ?_
  · have h : ea*eb + nrm K A*eb + ea*nrm L B + t < D*q * prodE (nrm K A) (nrm L B) ea eb t q := Nat.lt_mul_div_succ _ (Nat.mul_pos (by norm_num [D]) hq)
    have h' : ((ea:ℝ)*eb + nrm K A*eb + ea*nrm L B + t) < D*q * prodE (nrm K A) (nrm L B) ea eb t q := by exact_mod_cast h
    have ht' : (nrm (K+L) (ladd (lmul A B) (pad s (lsmul (-(D*q)) C))) : ℝ) = t := by rw [ht, errI]
    rw [ht', norm_inv, norm_inv, norm_mul, Complex.norm_natCast, Complex.norm_natCast, le_div_iff₀ hD]
    have e1 : (q:ℝ)⁻¹ * ((ea:ℝ)/D * (eb/D) + nrm K A/D * (eb/D) + ea/D * (nrm L B/D) + ((D:ℝ)*D)⁻¹ * t) * D
        = ((ea:ℝ)*eb + nrm K A*eb + ea*nrm L B + t) / (D*q) := by field_simp
    rw [e1, div_le_iff₀ (by positivity)]; linarith
  · rw [tp_add, tp_mul, tp_pad, tp_smul]; push_cast; field_simp; ring
theorem one_add_rep {K : ℤ} {A : List ℤ} {ε s : ℕ} {f : ℝ → ℂ} (h : Rep K A ε f) (hs : K + 2*s = 0) :
    Rep K (ladd A (pad s [(D:ℤ)])) ε (fun θ => 1 + f θ) := by
  have hDc : (D:ℂ) ≠ 0 := by exact_mod_cast D_pos.ne'
  refine Wn.congr h fun θ => ?_
  rw [tp_add, tp_pad, hs]; simp only [tp, e]; push_cast; field_simp; simp; ring

/-! one step: sinh of a wave list; K = 69, seven terms -/
def zOf (A : List ℤ) : List ℤ := cut 35 69 D (lmul A A)
def zE (A : List ℤ) (ε : ℕ) : ℕ := prodE (nrm (-69) A) (nrm (-69) A) ε ε (errI (-138) 35 (D*(1:ℕ)) (lmul A A) (zOf A)) 1
def hNext (Z : List ℤ) (ez q : ℕ) (H : List ℤ × ℕ) : List ℤ × ℕ :=
  let C := cut 34 69 (D*q) (lmul Z H.1)
  (ladd C (pad 34 [(D:ℤ)]), prodE (nrm (-68) Z) (nrm (-68) H.1) ez H.2 (errI (-136) 34 (D*q) (lmul Z H.1) C) q)
def h0 : List ℤ × ℕ := (pad 34 [(D:ℤ)], 0)
def hAll (Z : List ℤ) (ez : ℕ) : List ℤ × ℕ :=
  hNext Z ez 6 (hNext Z ez 20 (hNext Z ez 42 (hNext Z ez 72 (hNext Z ez 110 (hNext Z ez 156 h0)))))
def uOf (A H : List ℤ) : List ℤ := cut 34 70 D (lmul A H)
def uE (A H : List ℤ) (ε eh : ℕ) (C : List ℤ) : ℕ :=
  prodE (nrm (-69) A) (nrm (-68) H) ε eh (errI (-137) 34 (D*(1:ℕ)) (lmul A H) C) 1 + 2305844
theorem h0_rep : Rep (-68) h0.1 h0.2 (fun _ => 1) := by
  have hDc : (D:ℂ) ≠ 0 := by exact_mod_cast D_pos.ne'
  refine ((Wn.zero (ρ := ρ)).mono (by simp [h0])).congr fun θ => ?_
  simp only [h0]; rw [tp_pad]; simp only [tp, e]; push_cast; norm_num; field_simp; simp
theorem hNext_rep {Z : List ℤ} {ez q : ℕ} {H : List ℤ × ℕ} {z h : ℝ → ℂ} (hq : 0 < q) (hz : Rep (-68) Z ez z) (hh : Rep (-68) H.1 H.2 h) :
    Rep (-68) (hNext Z ez q H).1 (hNext Z ez q H).2 (fun θ => 1 + z θ * h θ / q) := by
  have := prod_rep (C := cut 34 69 (D*q) (lmul Z H.1)) (s := 34) hq hz hh
  exact one_add_rep this (by norm_num)
/-- **Step**: from waves for `U` to waves for `sinh U`. The final list `C` may be any list; its error is computed. -/
theorem step_rep {A Z H C : List ℤ} {ε ez eh : ℕ} {U : ℝ → ℂ} (hU : Rep (-69) A ε U)
    (hZ : Z = zOf A) (hez : ez = zE A ε) (hH : hAll Z ez = (H, eh)) (hM : 20 * (ε + nrm (-69) A) ≤ 21 * D) :
    Rep (-69) C (uE A H ε eh C) (fun θ => Complex.sinh (U θ)) := by
  have z1 : Rep (-68) Z ez (fun θ => U θ * U θ / (1:ℕ)) := by
    rw [hZ, hez]; exact prod_rep (C := zOf A) (s := 35) (by norm_num) hU hU
  have g := hNext_rep (q := 6) (by norm_num) z1 (hNext_rep (q := 20) (by norm_num) z1 (hNext_rep (q := 42) (by norm_num) z1
    (hNext_rep (q := 72) (by norm_num) z1 (hNext_rep (q := 110) (by norm_num) z1 (hNext_rep (q := 156) (by norm_num) z1 h0_rep)))))
  have g' : Rep (-68) H eh (fun θ => (1 + U θ * U θ / ((1:ℕ):ℂ) * (1 + U θ * U θ / ((1:ℕ):ℂ) * (1 + U θ * U θ / ((1:ℕ):ℂ) * (1 + U θ * U θ / ((1:ℕ):ℂ) * (1 + U θ * U θ / ((1:ℕ):ℂ) * (1 + U θ * U θ / ((1:ℕ):ℂ) * (1:ℂ) / ((156:ℕ):ℂ)) / ((110:ℕ):ℂ)) / ((72:ℕ):ℂ)) / ((42:ℕ):ℂ)) / ((20:ℕ):ℂ)) / ((6:ℕ):ℂ))) := by
    have k : Rep (-68) (hAll Z ez).1 (hAll Z ez).2 (fun θ => (1 + U θ * U θ / ((1:ℕ):ℂ) * (1 + U θ * U θ / ((1:ℕ):ℂ) * (1 + U θ * U θ / ((1:ℕ):ℂ) * (1 + U θ * U θ / ((1:ℕ):ℂ) * (1 + U θ * U θ / ((1:ℕ):ℂ) * (1 + U θ * U θ / ((1:ℕ):ℂ) * (1:ℂ) / ((156:ℕ):ℂ)) / ((110:ℕ):ℂ)) / ((72:ℕ):ℂ)) / ((42:ℕ):ℂ)) / ((20:ℕ):ℂ)) / ((6:ℕ):ℂ))) := g
    rw [hH] at k; exact k
  have p := prod_rep (C := C) (s := 34) (q := 1) (by norm_num) hU g'
  have hD := D_pos
  have M1 : (((ε + nrm (-69) A : ℕ):ℝ)/D) ≤ 21/20 := by
    rw [div_le_iff₀ hD]; have : ((20 * (ε + nrm (-69) A) : ℕ):ℝ) ≤ ((21 * D : ℕ):ℝ) := by exact_mod_cast hM
    push_cast at this ⊢; linarith
  have t := Wn.sinh_tail hρ hU.wn M1
  refine ((Wn.add p t).mono ?_).congr fun θ => ?_
  · have e0 : (2/10^12:ℝ) ≤ 2305844/D := by norm_num [D]
    have e1 : (-69:ℤ) + -68 = -137 := by norm_num
    rw [e1]; unfold uE; rw [Nat.cast_add, add_div]
    exact add_le_add (le_refl _) (by exact_mod_cast e0)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; push_cast; ring
end SineSum.W
#print axioms SineSum.W.step_rep
