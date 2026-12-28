import SineSum.Basic
/-! # Part 3: a small verified checker for "this integer polynomial is positive on this interval" -/
open Real Finset
namespace SineSum

/-- Value of the polynomial with coefficient list `p` (constant term first). -/
noncomputable def ev : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a :: p, u => a + u * ev p u
def add : List ℤ → List ℤ → List ℤ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: add p q
def smul (k : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: p => (k * a) :: smul k p
def mul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => add (smul a q) (0 :: mul p q)
def comp : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => add [a] (mul q (comp p q))
/-- `(p, den^k) ↦ den^(k + length p) * p(num/den)`, built from the front. -/
def hom (num den : List ℤ) : List ℤ → List ℤ × List ℤ
  | [] => ([], [1])
  | a :: p => match hom num den p with
    | (h, d) => (add (smul a (mul den d)) (mul num h), mul den d)

theorem ev_add (p q : List ℤ) (u : ℝ) : ev (add p q) u = ev p u + ev q u := by
  induction p generalizing q with
  | nil => simp [add, ev]
  | cons a p ih => cases q with
    | nil => simp [add, ev]
    | cons b q => simp only [add, ev, ih]; push_cast; ring
theorem ev_smul (k : ℤ) (p : List ℤ) (u : ℝ) : ev (smul k p) u = k * ev p u := by
  induction p with
  | nil => simp [smul, ev]
  | cons a p ih => simp only [smul, ev, ih]; push_cast; ring
theorem ev_mul (p q : List ℤ) (u : ℝ) : ev (mul p q) u = ev p u * ev q u := by
  induction p with
  | nil => simp [mul, ev]
  | cons a p ih => simp only [mul, ev, ev_add, ev_smul, ih]; push_cast; ring
theorem ev_comp (p q : List ℤ) (u : ℝ) : ev (comp p q) u = ev p (ev q u) := by
  induction p with
  | nil => simp [comp, ev]
  | cons a p ih => simp only [comp, ev, ev_add, ev_mul, ih]; ring
theorem ev_hom (num den p : List ℤ) (u : ℝ) (h : ev den u ≠ 0) :
    ev (hom num den p).1 u = (ev den u) ^ p.length * ev p (ev num u / ev den u) ∧
      ev (hom num den p).2 u = (ev den u) ^ p.length := by
  induction p with
  | nil => simp [hom, ev]
  | cons a p ih =>
    simp only [hom, ev, ev_add, ev_smul, ev_mul, ih.1, ih.2, List.length_cons, pow_succ]
    constructor
    · field_simp
    · ring

def nn : List ℤ → Bool
  | [] => true
  | a :: p => decide (0 ≤ a) && nn p
def nz : List ℤ → Bool
  | [] => false
  | a :: p => decide (0 < a) || nz p
def hd0 : List ℤ → Bool
  | [] => false
  | a :: _ => decide (0 < a)
theorem nn_ev {p : List ℤ} (h : nn p = true) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ ev p u := by
  induction p with
  | nil => simp [ev]
  | cons a p ih =>
    simp only [nn, Bool.and_eq_true, decide_eq_true_eq] at h
    have : (0 : ℝ) ≤ a := by exact_mod_cast h.1
    have := ih h.2
    simp only [ev]; positivity
theorem nz_ev {p : List ℤ} (h : nn p = true) (h' : nz p = true) {u : ℝ} (hu : 0 < u) : 0 < ev p u := by
  induction p with
  | nil => simp [nz] at h'
  | cons a p ih =>
    simp only [nn, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [nz, Bool.or_eq_true, decide_eq_true_eq] at h'
    have h1 : (0 : ℝ) ≤ a := by exact_mod_cast h.1
    have h2 := nn_ev h.2 hu.le
    simp only [ev]
    rcases h' with h' | h'
    · have : (0 : ℝ) < a := by exact_mod_cast h'
      positivity
    · have := ih h.2 h'
      positivity
theorem hd_ev {p : List ℤ} (h : nn p = true) (h' : hd0 p = true) {u : ℝ} (hu : 0 ≤ u) : 0 < ev p u := by
  cases p with
  | nil => simp [hd0] at h'
  | cons a p =>
    simp only [nn, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [hd0, decide_eq_true_eq] at h'
    have h1 : (0 : ℝ) < a := by exact_mod_cast h'
    have h2 := nn_ev h.2 hu
    simp only [ev]; positivity

/-- Substitute `c = (a + b u) / (D (1 + u))`, which sweeps `[a/D, b/D)` as `u` goes from 0 to ∞. -/
def tr (a b D : ℤ) (p : List ℤ) : List ℤ := (hom [a, b] [D, D] p).1
def good (q : List ℤ) : Bool := nn q && hd0 q
def goodO (q : List ℤ) : Bool := nn q && nz q
/-- Positive on `[a/D, b/D)`: try directly, otherwise split in half, at most `f` times. -/
def chk : ℕ → ℤ → ℤ → ℤ → List ℤ → Bool
  | 0, a, b, D, p => good (tr a b D p)
  | f + 1, a, b, D, p => good (tr a b D p) || (chk f (2 * a) (a + b) (2 * D) p && chk f (a + b) (2 * b) (2 * D) p)
/-- Positive on the open interval `(a/D, b/D)`. -/
def chkO : ℕ → ℤ → ℤ → ℤ → List ℤ → Bool
  | 0, a, b, D, p => goodO (tr a b D p)
  | f + 1, a, b, D, p => goodO (tr a b D p) || (chkO f (2 * a) (a + b) (2 * D) p && chk f (a + b) (2 * b) (2 * D) p)

theorem tr_ev {a b D : ℤ} (hD : 0 < D) (p : List ℤ) {c : ℝ} (h1 : (a : ℝ) ≤ c * D) (h2 : c * D < b) :
    ∃ u : ℝ, 0 ≤ u ∧ ((a : ℝ) < c * D → 0 < u) ∧ (0 < ev (tr a b D p) u → 0 < ev p c) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hb : 0 < (b : ℝ) - c * D := by linarith
  refine ⟨(c * D - a) / (b - c * D), div_nonneg (by linarith) hb.le, fun h => div_pos (by linarith) hb, fun h => ?_⟩
  set u : ℝ := (c * D - a) / (b - c * D) with hu
  have hu0 : 0 ≤ u := div_nonneg (by linarith) hb.le
  have e1 : ev [D, D] u = D * (1 + u) := by simp [ev]; ring
  have e2 : ev [a, b] u = a + b * u := by simp [ev]; ring
  have hden : 0 < ev [D, D] u := by rw [e1]; positivity
  have e3 : ev [a, b] u / ev [D, D] u = c := by
    rw [div_eq_iff hden.ne', e1, e2, hu]
    field_simp
    ring
  have := (ev_hom [a, b] [D, D] p u hden.ne').1
  rw [tr, this, e3] at h
  exact (mul_pos_iff_of_pos_left (pow_pos hden _)).1 h

theorem chk_sound (f : ℕ) : ∀ {a b D : ℤ} {p : List ℤ}, chk f a b D p = true → 0 < D →
    ∀ {c : ℝ}, (a : ℝ) ≤ c * D → c * D < b → 0 < ev p c := by
  have base : ∀ {a b D : ℤ} {p : List ℤ}, good (tr a b D p) = true → 0 < D →
      ∀ {c : ℝ}, (a : ℝ) ≤ c * D → c * D < b → 0 < ev p c := by
    intro a b D p h hD c h1 h2
    obtain ⟨u, hu, -, h3⟩ := tr_ev hD p h1 h2
    simp only [good, Bool.and_eq_true] at h
    exact h3 (hd_ev h.1 h.2 hu)
  induction f with
  | zero => intro a b D p h; exact base h
  | succ f ih =>
    intro a b D p h hD c h1 h2
    simp only [chk, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨hl, hr⟩
    · exact base h hD h1 h2
    · rcases lt_or_ge (c * (2 * D)) (a + b) with h3 | h3
      · exact ih hl (by omega) (by push_cast; linarith) (by push_cast; linarith)
      · exact ih hr (by omega) (by push_cast; linarith) (by push_cast; linarith)
theorem chkO_sound (f : ℕ) : ∀ {a b D : ℤ} {p : List ℤ}, chkO f a b D p = true → 0 < D →
    ∀ {c : ℝ}, (a : ℝ) < c * D → c * D < b → 0 < ev p c := by
  have base : ∀ {a b D : ℤ} {p : List ℤ}, goodO (tr a b D p) = true → 0 < D →
      ∀ {c : ℝ}, (a : ℝ) < c * D → c * D < b → 0 < ev p c := by
    intro a b D p h hD c h1 h2
    obtain ⟨u, -, hu, h3⟩ := tr_ev hD p h1.le h2
    simp only [goodO, Bool.and_eq_true] at h
    exact h3 (nz_ev h.1 h.2 (hu h1))
  induction f with
  | zero => intro a b D p h; exact base h
  | succ f ih =>
    intro a b D p h hD c h1 h2
    simp only [chkO, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨hl, hr⟩
    · exact base h hD h1 h2
    · rcases lt_or_ge (c * (2 * D)) (a + b) with h3 | h3
      · exact ih hl (by omega) (by push_cast; linarith) (by push_cast; linarith)
      · exact chk_sound f hr (by omega) (by push_cast; linarith) (by push_cast; linarith)

/-! ## The polynomials: `D·s_n(x) = sin x · P_n(cos x)` -/
/-- Adds `D/(k+1)·a + D/(k+2)·b + …` (`f` terms), where `a, b, …` follow the recurrence for `sin(jx)/sin x`. -/
def pn (D : ℤ) : ℕ → ℤ → List ℤ → List ℤ → List ℤ → List ℤ
  | 0, _, _, _, acc => acc
  | f + 1, k, a, b, acc => pn D f (k + 1) b (add (0 :: smul 2 b) (smul (-1) a)) (add acc (smul (D / (k + 1)) a))
/-- `lcm(1, …, 20)` -/
def D20 : ℤ := 232792560
def Pn (n : ℕ) : List ℤ := pn D20 n 0 [1] [0, 2] []
/-- `5·D·(s_n - (3/5) L)/sin x` -/
def An (n : ℕ) : List ℤ := add (smul 5 (Pn n)) [-3 * D20, -3 * D20]
/-- `10⁴·D·(0.88 s_n(x) + 0.0391 s_n(3x) - 0.0019 sin x - L/2)/sin x` -/
def Mn (n : ℕ) : List ℤ :=
  add (add (smul 8800 (Pn n)) (smul 391 (mul (comp (Pn n) [0, -3, 0, 4]) [-1, 0, 4]))) [-5019 * D20, -5000 * D20]

theorem pn_ev (D : ℤ) (θ : ℝ) (f : ℕ) : ∀ (k : ℕ) (a b acc : List ℤ), (∀ j ∈ range f, ((k + j + 1 : ℕ) : ℤ) ∣ D) →
    sin θ * ev a (cos θ) = sin (((k : ℝ) + 1) * θ) → sin θ * ev b (cos θ) = sin (((k : ℝ) + 2) * θ) →
    sin θ * ev (pn D f k a b acc) (cos θ) =
      sin θ * ev acc (cos θ) + D * ∑ j ∈ range f, sin (((k : ℝ) + j + 1) * θ) / ((k : ℝ) + j + 1) := by
  induction f with
  | zero => intro k a b acc _ _ _; simp [pn]
  | succ f ih =>
    intro k a b acc hD ha hb
    have hk : ((k + 1 : ℕ) : ℤ) ∣ D := by simpa using hD 0 (by simp)
    obtain ⟨m, hm⟩ := hk
    have hk0 : ((k + 1 : ℕ) : ℤ) ≠ 0 := by positivity
    have hdiv : D / ((k : ℤ) + 1) = m := by
      rw [hm]; push_cast at hk0 ⊢; exact Int.mul_ediv_cancel_left _ hk0
    have hmR : (D : ℝ) = ((k : ℝ) + 1) * m := by rw [hm]; push_cast; ring
    have hrec : sin θ * ev (add (0 :: smul 2 b) (smul (-1) a)) (cos θ) = sin ((((k + 1 : ℕ) : ℝ) + 2) * θ) := by
      rw [ev_add, ev, ev_smul, ev_smul]
      have e1 := Real.sin_add (((k : ℝ) + 2) * θ) θ
      have e2 := Real.sin_sub (((k : ℝ) + 2) * θ) θ
      rw [show ((k : ℝ) + 2) * θ + θ = (((k + 1 : ℕ) : ℝ) + 2) * θ by push_cast; ring] at e1
      rw [show ((k : ℝ) + 2) * θ - θ = ((k : ℝ) + 1) * θ by ring] at e2
      push_cast at e1 ⊢
      linear_combination 2 * cos θ * hb - ha - e1 - e2
    have := ih (k + 1) b (add (0 :: smul 2 b) (smul (-1) a)) (add acc (smul (D / (k + 1)) a))
      (fun j hj => by
        have := hD (j + 1) (by simp at hj ⊢; omega)
        rwa [show k + (j + 1) + 1 = k + 1 + j + 1 by ring] at this)
      (by rw [hb]; push_cast; ring_nf) hrec
    simp only [pn]
    push_cast at this ⊢
    rw [this, ev_add, ev_smul, hdiv, sum_range_succ', mul_add, mul_add]
    have e : sin θ * (m * ev a (cos θ)) = D * (sin (((k : ℝ) + 1) * θ) / ((k : ℝ) + 1)) := by
      rw [hmR, ← ha]; field_simp
    rw [e]
    have e' : ∀ j : ℕ, sin (((k : ℝ) + 1 + j + 1) * θ) / ((k : ℝ) + 1 + j + 1) =
        sin (((k : ℝ) + (j + 1) + 1) * θ) / ((k : ℝ) + (j + 1) + 1) := fun j => by ring_nf
    simp only [e', Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
    ring

theorem dvd_D20 : ∀ j ∈ range 20, ((j + 1 : ℕ) : ℤ) ∣ D20 := by decide +kernel
theorem Pn_ev {n : ℕ} (hn : n ≤ 20) (θ : ℝ) : sin θ * ev (Pn n) (cos θ) = D20 * s n θ := by
  have := pn_ev D20 θ n 0 [1] [0, 2] [] (fun j hj => by
    simpa using dvd_D20 j (by simp at hj ⊢; omega)) (by simp [ev]) (by simp [ev, Real.sin_two_mul]; ring)
  simpa [Pn, ev, s] using this

end SineSum
