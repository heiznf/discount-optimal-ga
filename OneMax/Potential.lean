import OneMax.LongHorizon
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Equations (11)–(14), specialized to the square-root potential. -/
noncomputable section
namespace OneMax.Bellman.Model
open Finset Real
variable {A : Type*} (M : Model A)

def T (k : ℕ) : ℝ := √((M.n:ℝ)*k)

theorem dominates {k : ℕ} (hk : k ≤ M.n) : (k:ℝ) ≤ M.T k := by
  have hx : (k:ℝ) ≤ M.n := by exact_mod_cast hk
  unfold T
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (M.n:ℝ)*k),
    mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg k : (0:ℝ) ≤ k),
    Real.sqrt_nonneg ((M.n:ℝ)*k)]

theorem sqrt_prod {n x y : ℝ} (hn : 0 < n) (hx : 0 ≤ x) :
    √(x/n) * √(n*y) = √(x*y) := by
  rw [← Real.sqrt_mul (div_nonneg hx hn.le)]
  congr 1; field_simp

/-- (11), expressed without division by the current square root. -/
theorem pointwise {n x y : ℝ} (hn : 0 < n) (hy : 0 ≤ y) (hxy : y ≤ x) :
    √(x/n) * (√(n*x) - √(n*y)) ≤ x-y ∧
    x-y ≤ 2 * √(x/n) * (√(n*x) - √(n*y)) := by
  have hx := hy.trans hxy
  have h1 : √(x/n) * (√(n*x) - √(n*y)) = x - √(x*y) := by
    rw [mul_sub, sqrt_prod hn hx, sqrt_prod hn hx, Real.sqrt_mul_self hx]
  rw [mul_assoc 2, h1]
  have h2 : y ≤ √(x*y) := by
    nth_rw 1 [← Real.sqrt_mul_self hy]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hxy hy)
  have h3 : 2*√(x*y) ≤ x+y := by
    rw [Real.sqrt_mul hx]
    nlinarith [sq_nonneg (√x-√y), Real.sq_sqrt hx, Real.sq_sqrt hy]
  constructor <;> linarith

theorem next_constant (μ : ℕ → A) {d : ℕ} (hd : 0 < d) (hn : d ≤ M.n) (c : ℝ) :
    M.next μ (fun _ => c) d = c := by
  unfold next
  rw [← sum_mul, ← add_mul, add_comm, M.mass d hd hn, one_mul]

theorem next_drop (μ : ℕ → A) (f : ℕ → ℝ) (b : ℝ)
    {d : ℕ} (hd : 0 < d) (hn : d ≤ M.n) :
    M.next μ (fun j => b * (f d - f j)) d = b * (f d - M.next μ f d) := by
  have h : (fun j => b * (f d - f j)) = (fun j => b * f d + (-b)*f j) := by
    funext; ring
  rw [h, M.next_linear μ (fun _ => b * f d) f (-b), M.next_constant μ hd hn]
  ring

theorem next_local (μ : ℕ → A) {d : ℕ} (hd : 0 < d) (hn : d ≤ M.n)
    (u v : ℕ → ℝ) (huv : ∀ k, k ≤ d → u k ≤ v k) : M.next μ u d ≤ M.next μ v d := by
  refine add_le_add (mul_le_mul_of_nonneg_left (huv d le_rfl) (M.diag d hd hn _)) (sum_le_sum ?_)
  intro k hk
  have hk' := mem_range.mp hk
  exact mul_le_mul_of_nonneg_left (huv k hk'.le) (M.prob d hd hn _ _ hk')

theorem drift (μ : ℕ → A) {d : ℕ} (hd : 0 < d) (hn : d ≤ M.n) :
    let s := √((d:ℝ)/M.n)
    let Δ := M.T d - M.next μ M.T d
    let g := (d:ℝ) - M.next μ Nat.cast d
    s * Δ ≤ g ∧ g ≤ 2*s*Δ := by
  let s := √((d:ℝ)/M.n)
  have hn' : (0:ℝ) < M.n := Nat.cast_pos.mpr (hd.trans_le hn)
  have cmp (j : ℕ) (hj : j ≤ d) := pointwise hn' (Nat.cast_nonneg j)
    (Nat.cast_le.mpr hj : (j:ℝ) ≤ d)
  have lo := M.next_local μ hd hn (fun j => s * (M.T d - M.T j))
    (fun j => 1 * ((d:ℝ) - j)) (fun k hk => by rw [one_mul]; exact (cmp k hk).1)
  have hi := M.next_local μ hd hn (fun j => 1 * ((d:ℝ) - j))
    (fun j => 2*s*(M.T d - M.T j)) (fun k hk => by rw [one_mul]; exact (cmp k hk).2)
  rw [M.next_drop μ M.T s hd hn, M.next_drop μ Nat.cast 1 hd hn, one_mul] at lo
  rw [M.next_drop μ M.T (2*s) hd hn, M.next_drop μ Nat.cast 1 hd hn, one_mul] at hi
  exact ⟨lo,hi⟩

/-- The universal gain bound gives the occupation multiplier 2n/a. -/
theorem time_factor (μ : ℕ → A) {d : ℕ} (hd : 0 < d) (hn : d ≤ M.n)
    {a : ℝ} (ha : 0 < a) (h : a*((d:ℝ)/M.n) ≤ (d:ℝ) - M.next μ Nat.cast d) :
    M.next μ M.T d ≤ (2*(M.n:ℝ)/a) * (M.T d - M.next μ M.T d) := by
  have hx : (0:ℝ) < M.n := Nat.cast_pos.mpr (hd.trans_le hn)
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hs : 0 < √((d:ℝ)/M.n) := by positivity
  have e : √((d:ℝ)/M.n) * M.T d = (d:ℝ) := by
    rw [T, sqrt_prod hx hd'.le, Real.sqrt_mul_self hd'.le]
  have hl := h.trans (M.drift μ hd hn).2
  have hstep : a * M.T d ≤ 2 * M.n * (M.T d - M.next μ M.T d) := by
    apply le_of_mul_le_mul_left _ hs
    rw [← mul_div_assoc, div_le_iff₀ hx] at hl
    linarith only [hl, congrArg (a * ·) e]
  have ht : 0 ≤ a*M.T d := mul_nonneg ha.le (Real.sqrt_nonneg _)
  have hdrop : 0 ≤ M.T d - M.next μ M.T d :=
    nonneg_of_mul_nonneg_right (ht.trans hstep) (by positivity : (0:ℝ) < 2*M.n)
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  linarith only [hstep, mul_nonneg ha.le hdrop]

/-- If a covered action achieves the lower gain from Lemma 1, its cost
is at most 2/a₁ times the expected decrease of the potential. -/
theorem good_step (μ : ℕ → A) {d : ℕ} (hd : 0 < d) (hn : d ≤ M.n)
    {a : ℝ} (ha : 0 < a)
    (h : a*M.cost d (μ d)*√((d:ℝ)/M.n) ≤ (d:ℝ) - M.next μ Nat.cast d) :
    M.cost d (μ d) ≤ 2/a * (M.T d - M.next μ M.T d) := by
  have hx : (0:ℝ) < M.n := Nat.cast_pos.mpr (hd.trans_le hn)
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < √((d:ℝ)/M.n))
  linarith only [h.trans (M.drift μ hd hn).2]

end OneMax.Bellman.Model
