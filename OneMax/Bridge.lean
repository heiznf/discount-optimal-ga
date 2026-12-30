import OneMax.ExactLast
import OneMax.Threshold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Semantics of the exact integer tests in ExactLast. -/
noncomputable section
namespace OneMax.ExactLast

def score (r : Row) (γ : ℝ) :=
  OneMax.Threshold.value ((r.success : ℝ) / r.den) ((r.cost : ℝ) / r.den) γ

def denom (a : Row) (g d : ℕ) : ℝ :=
  ((d:ℝ)-g)*a.den + g*a.success

lemma scaled {a : Row} {g d : ℕ} (ha : 0 < a.success) (hb : a.success ≤ a.den)
    (hg : g ≤ d) (hd : 0 < d) :
    0 < denom a g d ∧ score a ((g:ℝ)/d) =
      ((a.success:ℝ)-a.cost)*d / denom a g d := by
  have hu : 0 < (a.den:ℝ) := by exact_mod_cast ha.trans_le hb
  have hs : 0 < (a.success:ℝ) := by exact_mod_cast ha
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  have hq : 0 ≤ (d:ℝ)-g := sub_nonneg.mpr (by exact_mod_cast hg)
  have hn : 0 < denom a g d := by
    unfold denom
    by_cases h : g = 0
    · rw [h]; simp [mul_pos hp hu]
    · have hg' : 0 < (g:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
      exact add_pos_of_nonneg_of_pos (mul_nonneg hq hu.le) (mul_pos hg' hs)
  refine ⟨hn, ?_⟩
  unfold score OneMax.Threshold.value
  have ht : 1 - (g:ℝ)/d + (g:ℝ)/d * ((a.success:ℝ)/a.den) =
      denom a g d / ((d:ℝ) * a.den) := by
    unfold denom
    field_simp
  rw [ht, div_div_eq_mul_div]
  field_simp

/-- The integer comparator is sound for the *real* discounted value in (5). -/
theorem better_sound {a b : Row} {g d : ℕ} (h : better a b g d = true) :
    score b ((g:ℝ)/d) < score a ((g:ℝ)/d) := by
  simp only [better, valid, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨has,had⟩,hac⟩,⟨⟨hbs,hbd⟩,hbc⟩⟩,hg⟩,hd⟩,hlt⟩
  obtain ⟨hA, ea⟩ := scaled has had hg hd
  obtain ⟨hB, eb⟩ := scaled hbs hbd hg hd
  rw [ea, eb, div_lt_div_iff₀ hB hA]
  have hc : ((a.cost:ℝ)-a.success) * denom b g d <
      ((b.cost:ℝ)-b.success) * denom a g d := by
    unfold denom
    rw [← Nat.cast_sub (had.trans hac), ← Nat.cast_sub (hbd.trans hbc), ← Nat.cast_sub hg]
    exact_mod_cast hlt
  linarith only [mul_lt_mul_of_pos_right hc (by exact_mod_cast hd : 0 < (d:ℝ))]

def StrictWinner (n a : ℕ) (grid : List ℕ) (γ : ℝ) : Prop :=
  a ∈ grid ∧ ∀ b ∈ grid, b ≠ a → score (row n b) γ < score (row n a) γ

theorem wins_sound {n a g d : ℕ} {grid : List ℕ} (h : wins n a grid g d = true) :
    StrictWinner n a grid ((g:ℝ)/d) := by
  simp only [wins, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq] at h
  exact ⟨h.1, fun b hb hba => better_sound ((h.2 b hb).resolve_left hba)⟩

def Switch (n m : ℕ) (grid : List ℕ) : Prop :=
  StrictWinner n 1 grid (99/100) ∧ StrictWinner n m grid (199/200)

theorem switches {n a g : ℕ} {grid : List ℕ} (h : endpoints n a grid g = true) :
    Switch n a grid := by
  simp only [endpoints, Bool.and_eq_true] at h
  constructor
  · simpa only [Nat.cast_ofNat] using wins_sound h.1.1.1
  · simpa only [Nat.cast_ofNat] using wins_sound h.1.1.2

/-- The four d=1 claims of Proposition 1 using the exact formulas, without
    supplied policy vectors, residuals or floating point computations. -/
theorem proposition_one_last :
    Switch 50 8 [1,2,4,8,16,32] ∧
    Switch 100 8 [1,2,4,8,16,32,64] ∧
    Switch 200 16 [1,2,4,8,16,32,64,128] ∧
    Switch 300 16 [1,2,4,8,16,32,64,128,256] :=
  ⟨switches last50, switches last100, switches last200, switches last300⟩

/-- The 100-bit example exhibits an actual reversal, even with exact
    optimization. At γ = 1 the score at distance one equals 1 - j. -/
theorem reversal :
    score (row 100 8) (99/100) < score (row 100 1) (99/100) ∧
    score (row 100 1) 1 < score (row 100 8) 1 := by
  constructor
  · exact proposition_one_last.2.1.1.2 8 (by decide) (by decide)
  · simpa only [Nat.cast_one, div_one] using better_sound figureTwo.2.2

end OneMax.ExactLast
