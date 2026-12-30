import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Corollary 1. Write q = n(1-γ) = n/H, including q=0 at γ=1.
    An eventually bounded q means H = Ω(n), with no infinite real in Lean.
    The expansion and cost sandwich are explicit inputs, not axioms. -/
noncomputable section
namespace OneMax.Horizon
open Real Filter

def ratio (x q : ℝ) : ℝ := min x (max 1 (q^2))

/-- The clamped scale of Theorem 1 for any finite positive horizon. -/
theorem ratio_eq {x H : ℝ} (hx : 1 ≤ x) (hh : 0 < H) :
    ratio x (x/H) = x / min x (max 1 (H^2/x)) := by
  have h : 0 < x := by linarith
  by_cases h1 : H^2 ≤ x
  · have ha : H^2 / x ≤ 1 := (div_le_iff₀ h).mpr (by linarith)
    have hb : x ≤ (x/H)^2 := by
      rw [div_pow, le_div_iff₀ (by positivity : 0 < H^2)]
      nlinarith [mul_le_mul_of_nonneg_left h1 h.le]
    unfold ratio
    rw [max_eq_left ha, min_eq_right hx, div_one, min_eq_left (le_max_of_le_right hb)]
  · have ha : 1 ≤ H^2 / x := (le_div_iff₀ h).mpr (by linarith)
    unfold ratio
    rw [max_eq_right ha, div_pow]
    by_cases h2 : H^2 ≤ x^2
    · have h3 : H^2/x ≤ x := (div_le_iff₀ h).mpr (by nlinarith)
      have h4 : 1 ≤ x^2/H^2 := (le_div_iff₀ (by positivity : 0 < H^2)).mpr (by linarith)
      have h5 : x^2/H^2 ≤ x := (div_le_iff₀ (by positivity : 0 < H^2)).mpr
        (by nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge h1) h.le])
      rw [max_eq_right h4, min_eq_right h5, min_eq_right h3]
      field_simp
    · have h3 : x ≤ H^2/x := (le_div_iff₀ h).mpr (by nlinarith)
      have h4 : x^2/H^2 ≤ 1 := (div_le_iff₀ (by positivity : 0 < H^2)).mpr (by linarith)
      rw [max_eq_left h4, min_eq_right hx, min_eq_left h3, div_self h.ne']

theorem undiscounted_ratio {x : ℝ} (hx : 1 ≤ x) : ratio x 0 = 1 := by
  simp [ratio, min_eq_right hx]

/-- The two-sided Θ(n) criterion for random-start cost. -/
def LinearCost (J : ℕ → ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in atTop, a * n ≤ J n ∧ J n ≤ b * n

def LongHorizon (q : ℕ → ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, q n ≤ K

/-- Main equivalence of Corollary 1. The coefficient c specializes to e-1.
    No monotonicity of the sequence of discount factors is required. -/
theorem linear_iff {J q : ℕ → ℝ} {c B a : ℝ}
    (hc : 0 < c) (ha : 0 < a)
    (lower : ∀ᶠ n : ℕ in atTop, a * n ≤ J n)
    (hq : ∀ᶠ n : ℕ in atTop, 0 ≤ q n)
    (expansion : ∀ᶠ n : ℕ in atTop,
      |J n - c * n * log (ratio n (q n))| ≤ B * n) :
    LinearCost J ↔ LongHorizon q := by
  constructor
  · rintro ⟨_, b, _, hb⟩
    let K := exp ((b+B)/c)
    have hk : 0 < K := Real.exp_pos _
    refine ⟨K+1, by linarith, ?_⟩
    obtain ⟨N,hN⟩ := exists_nat_gt K
    filter_upwards [hb, expansion, eventually_ge_atTop N] with n h1 he hn
    have hnk : K < n := hN.trans_le (Nat.cast_le.mpr hn)
    have hn' : (0 : ℝ) < n := hk.trans hnk
    have hlog : log (ratio n (q n)) ≤ (b+B)/c := by
      rw [le_div_iff₀ hc]
      apply le_of_mul_le_mul_right _ hn'
      linarith [h1.2, (abs_le.mp he).1]
    have hx : 0 < ratio n (q n) := lt_min hn' (lt_max_of_lt_left zero_lt_one)
    have hcut : ratio n (q n) ≤ K := (Real.log_le_iff_le_exp hx).mp hlog
    have hs : (q n)^2 ≤ K := by
      by_contra! hf
      exact (not_lt.mpr hcut) (lt_min hnk (lt_max_of_lt_right hf))
    nlinarith [sq_nonneg (q n - 1)]
  · rintro ⟨K, hk, hbound⟩
    refine ⟨a, c * log (max 1 (K^2)) + B, ha, ?_⟩
    filter_upwards [lower, hq, expansion, hbound, eventually_ge_atTop 1] with n hl h0 he h1 hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hx : 0 < ratio n (q n) := lt_min hn' (lt_max_of_lt_left zero_lt_one)
    have hr : ratio n (q n) ≤ max 1 (K^2) :=
      (min_le_right _ _).trans (max_le_max le_rfl (by nlinarith))
    have hu := mul_le_mul_of_nonneg_left (Real.log_le_log hx hr) (mul_pos hc hn').le
    exact ⟨hl, by linarith [(abs_le.mp he).2]⟩

/-- Short horizons q² ≥ n retain the full logarithm, with exactly the
    same error constant as the assumed expansion. -/
theorem short {x q J c B : ℝ} (hq : x ≤ q^2)
    (he : |J - c*x*log (ratio x q)| ≤ B*x) :
    |J - c*x*log x| ≤ B*x := by
  rwa [show ratio x q = x from min_eq_left (le_max_of_le_right hq)] at he

/-- If n/H → 0, the relative excess tends to zero. -/
theorem relative_limit {J opt q : ℕ → ℝ} {a C : ℝ} (ha : 0 < a)
    (hopt : ∀ᶠ n : ℕ in atTop, a * n ≤ opt n)
    (he : ∀ᶠ n : ℕ in atTop, 0 ≤ J n - opt n ∧ J n - opt n ≤ C * n * q n)
    (hlim : Tendsto q atTop (nhds 0)) :
    Tendsto (fun n => J n / opt n) atTop (nhds 1) := by
  have hu : Tendsto (fun n => 1 + C/a * q n) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add (hlim.const_mul (C/a))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [hopt, he, eventually_ge_atTop 1] with n ho h hn
    have hp := (mul_pos ha (Nat.cast_pos.mpr hn : (0:ℝ)<n)).trans_le ho
    exact (le_div_iff₀ hp).mpr (by linarith [h.1])
  · filter_upwards [hopt, he, eventually_ge_atTop 1] with n ho h hn
    have hn' : (0:ℝ)<n := Nat.cast_pos.mpr hn
    have hp := (mul_pos ha hn').trans_le ho
    have hq : 0 ≤ C * q n := nonneg_of_mul_nonneg_right (by linarith [h.1,h.2]) hn'
    have h2 := mul_le_mul_of_nonneg_left ho hq
    rw [div_le_iff₀ hp]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left h.2 ha.le]

end OneMax.Horizon
