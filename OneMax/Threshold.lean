import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The last nonterminal state (Section 5)

All quantities below are real. The probabilistic input is the one-state
recursion after conditioning on a generation. No independence of cost
and success is needed. The finite-grid argument takes the success rates
and expected costs as input. It does not assume a switching threshold.
-/

noncomputable section

namespace OneMax.Threshold

variable {α : Type*}

/-- Return after choosing an action with success probability s and expected
cost c once, and using continuation value x on failure. -/
def step (s c γ x : ℝ) : ℝ := s - c + γ * (1 - s) * x

def value (s c γ : ℝ) : ℝ := (s - c) / (1 - γ + γ * s)

/-- The undiscounted cost recursion in (5) has exactly one solution. -/
theorem cost_iff {s c j : ℝ} (hs : 0 < s) :
    j = c + (1 - s) * j ↔ j = c / s := by
  rw [eq_div_iff hs.ne']
  constructor <;> intro h <;> linarith only [h]

private theorem den_pos {s γ : ℝ} (hs : 0 < s) (hg : 0 ≤ γ) (hg' : γ ≤ 1) :
    0 < 1 - γ + γ * s := by
  rcases hg.eq_or_lt with h | h
  · rw [← h]
    simp
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hg') (mul_pos h hs)

/-- Discounted fixed point in (5), including the undiscounted endpoint. -/
theorem value_iff {s c γ x : ℝ} (hs : 0 < s) (hg : 0 ≤ γ) (hg' : γ ≤ 1) :
    x = step s c γ x ↔ x = value s c γ := by
  unfold step value
  rw [eq_div_iff (den_pos hs hg hg').ne']
  constructor <;> intro h <;> linarith only [h]

theorem bellman_ineq_iff {s c γ x : ℝ} (hs : 0 < s) (hg : 0 ≤ γ) (hg' : γ ≤ 1) :
    step s c γ x ≤ x ↔ value s c γ ≤ x := by
  unfold step value
  rw [div_le_iff₀ (den_pos hs hg hg')]
  constructor <;> intro h <;> linarith only [h]

/-- For the full finite action set, the maximum in Section 5.1 is precisely
the unique Bellman solution. Equality actions are exactly maximizing actions. -/
theorem finite_bellman {A : Finset α} (hne : A.Nonempty) (s c : α → ℝ)
    (hs : ∀ i ∈ A, 0 < s i) {γ x : ℝ} (hg : 0 ≤ γ) (hg' : γ ≤ 1) :
    ((∀ i ∈ A, step (s i) (c i) γ x ≤ x) ∧
      (∃ i ∈ A, x = step (s i) (c i) γ x)) ↔
    x = A.sup' hne (fun i => value (s i) (c i) γ) := by
  constructor
  · rintro ⟨h, i, hi, hix⟩
    apply le_antisymm
    · rw [(value_iff (hs i hi) hg hg').mp hix]
      exact Finset.le_sup' (fun j => value (s j) (c j) γ) hi
    · exact (Finset.sup'_le_iff hne (fun j => value (s j) (c j) γ)).mpr fun j hj =>
        (bellman_ineq_iff (hs j hj) hg hg').mp (h j hj)
  · intro h
    constructor
    · intro i hi
      apply (bellman_ineq_iff (hs i hi) hg hg').mpr
      rw [h]
      exact Finset.le_sup' (fun j => value (s j) (c j) γ) hi
    · obtain ⟨i, hi, hi'⟩ := Finset.exists_mem_eq_sup' hne (fun j => value (s j) (c j) γ)
      exact ⟨i, hi, (value_iff (hs i hi) hg hg').mpr (h.trans hi')⟩

/-- The strict comparison immediately following (5). -/
theorem comparison {b s c γ : ℝ} (hb : 0 < b) (hs : 0 < s)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1) :
    value b 1 γ < value s c γ ↔ (1 - γ) * (1 - b) * (c - 1) < s - c * b := by
  unfold value
  rw [div_lt_div_iff₀ (den_pos hb hg hg') (den_pos hs hg hg')]
  constructor <;> intro h <;> linarith only [h]

/-- Individual clipped ratio in (6). Here b is the success probability
of the baseline, whose cost is one. -/
def ratio (b s c : ℝ) : ℝ := max (s - c * b) 0 / ((1 - b) * (c - 1))

theorem beats_iff {b s c γ : ℝ} (hb : 0 < b) (hb' : b < 1) (hs : 0 < s)
    (hc : 1 < c) (hg : 0 ≤ γ) (hg' : γ ≤ 1) :
    value b 1 γ < value s c γ ↔ 1 - γ < ratio b s c := by
  have hd := mul_pos (sub_pos.mpr hb') (sub_pos.mpr hc)
  rw [comparison hb hs hg hg', ratio, lt_div_iff₀ hd, lt_max_iff, mul_assoc]
  exact (or_iff_left (not_lt.mpr (mul_nonneg (sub_nonneg.mpr hg') hd.le))).symm

theorem loses_iff {b s c γ : ℝ} (hb : 0 < b) (hb' : b < 1) (hs : 0 < s)
    (hc : 1 < c) (hg : 0 ≤ γ) (hg' : γ < 1) :
    value s c γ < value b 1 γ ↔ ratio b s c < 1 - γ := by
  have hd := mul_pos (sub_pos.mpr hb') (sub_pos.mpr hc)
  unfold value ratio
  rw [div_lt_div_iff₀ (den_pos hs hg hg'.le) (den_pos hb hg hg'.le), div_lt_iff₀ hd,
      max_lt_iff, and_iff_left (mul_pos (sub_pos.mpr hg') hd)]
  constructor <;> intro h <;> linarith only [h]

/-- The competitors exclude action 1. The GA charges at least two
evaluations for each of these. No facts about the asymptotic grid enter. -/
structure Grid (ι : Type*) where
  A : Finset ι
  nonempty : A.Nonempty
  b : ℝ
  s : ι → ℝ
  c : ι → ℝ
  hb : 0 < b
  hb' : b < 1
  hs : ∀ i ∈ A, 0 < s i
  hs' : ∀ i ∈ A, s i ≤ 1
  hc : ∀ i ∈ A, 2 ≤ c i

namespace Grid

variable (G : Grid α)

/-- Right-hand side of (6). -/
def R : ℝ := G.A.sup' G.nonempty (fun i => ratio G.b (G.s i) (G.c i))

/-- Equivalent to a strict advantage in cost at the undiscounted endpoint. -/
def Gain : Prop := ∃ i ∈ G.A, G.c i * G.b < G.s i

theorem cost_gt {i : α} (hi : i ∈ G.A) : 1 < G.c i := by
  linarith only [G.hc i hi]

theorem rate_lt_one : G.R < 1 := by
  apply (Finset.sup'_lt_iff G.nonempty).mpr
  intro i hi
  have hd := mul_pos (sub_pos.mpr G.hb') (sub_pos.mpr (G.cost_gt hi))
  rw [ratio, div_lt_iff₀ hd, one_mul, max_lt_iff]
  exact ⟨by linarith only [G.hb, G.hs' i hi, G.hc i hi], hd⟩

theorem rate_pos (hg : G.Gain) : 0 < G.R := by
  obtain ⟨i, hi, h⟩ := hg
  apply (Finset.lt_sup'_iff G.nonempty).mpr
  exact ⟨i, hi, div_pos (lt_max_of_lt_left (sub_pos.mpr h))
    (mul_pos (sub_pos.mpr G.hb') (sub_pos.mpr (G.cost_gt hi)))⟩
/-- Baseline is the unique best action. -/
def Unique (γ : ℝ) : Prop := ∀ i ∈ G.A, value (G.s i) (G.c i) γ < value G.b 1 γ

/-- Baseline ties for the maximum with at least one competitor. -/
def Tie (γ : ℝ) : Prop :=
  (∀ i ∈ G.A, value (G.s i) (G.c i) γ ≤ value G.b 1 γ) ∧
  (∃ i ∈ G.A, value (G.s i) (G.c i) γ = value G.b 1 γ)

/-- Some competitor is strictly better than the baseline. -/
def Beaten (γ : ℝ) : Prop := ∃ i ∈ G.A, value G.b 1 γ < value (G.s i) (G.c i) γ

theorem unique_iff {γ : ℝ} (h : 0 ≤ γ) (h' : γ < 1) :
    G.Unique γ ↔ G.R < 1 - γ := by
  rw [R, Finset.sup'_lt_iff]
  exact forall_congr' fun i => forall_congr' fun hi =>
    loses_iff G.hb G.hb' (G.hs i hi) (G.cost_gt hi) h h'

theorem beaten_iff {γ : ℝ} (h : 0 ≤ γ) (h' : γ ≤ 1) :
    G.Beaten γ ↔ 1 - γ < G.R := by
  rw [R, Finset.lt_sup'_iff]
  constructor
  · rintro ⟨i, hi, hv⟩
    exact ⟨i, hi, (beats_iff G.hb G.hb' (G.hs i hi) (G.cost_gt hi) h h').mp hv⟩
  · rintro ⟨i, hi, hv⟩
    exact ⟨i, hi, (beats_iff G.hb G.hb' (G.hs i hi) (G.cost_gt hi) h h').mpr hv⟩

theorem tie_iff {γ : ℝ} (h : 0 ≤ γ) (h' : γ < 1) :
    G.Tie γ ↔ 1 - γ = G.R := by
  constructor
  · rintro ⟨ha, i, hi, he⟩
    apply le_antisymm
    · apply le_of_not_gt
      intro hr
      exact ((G.unique_iff h h').mpr hr i hi).ne he
    · apply le_of_not_gt
      intro hr
      obtain ⟨j, hj, hjv⟩ := (G.beaten_iff h h'.le).mpr hr
      exact hjv.not_ge (ha j hj)
  · intro hr
    have ha : ∀ i ∈ G.A, value (G.s i) (G.c i) γ ≤ value G.b 1 γ := by
      intro i hi
      apply le_of_not_gt
      intro hv
      exact hr.not_lt ((G.beaten_iff h h'.le).mp ⟨i, hi, hv⟩)
    obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' G.nonempty
      (fun j => ratio G.b (G.s j) (G.c j))
    refine ⟨ha, i, hi, le_antisymm (ha i hi) (le_of_not_gt ?_)⟩
    intro hv
    exact (hr.trans he).symm.not_lt
      ((loses_iff G.hb G.hb' (G.hs i hi) (G.cost_gt hi) h h').mp hv)

/-- A real parametrization of finite horizons H ≥ 1. -/
def discount (H : ℝ) : ℝ := 1 - 1 / H

/-- When the grid admits an improvement at γ = 1, (6) gives a unique
finite critical horizon with both strict regimes and the precise tie.
The final conjunct includes γ = 1 separately, where H would be infinite. -/
theorem finite_threshold (hg : G.Gain) :
    1 < 1 / G.R ∧ 1 / (1 / G.R) = G.R ∧
    (∀ H : ℝ, 1 ≤ H →
      (G.Unique (discount H) ↔ H < 1 / G.R) ∧
      (G.Tie (discount H) ↔ H = 1 / G.R) ∧
      (G.Beaten (discount H) ↔ 1 / G.R < H)) ∧ G.Beaten 1 := by
  have hr := G.rate_pos hg
  have ht : 1 < 1 / G.R := by
    rw [lt_div_iff₀ hr, one_mul]
    exact G.rate_lt_one
  refine ⟨ht, one_div_one_div _, ?_, ?_⟩
  · intro H hH
    have hp : 0 < H := lt_of_lt_of_le zero_lt_one hH
    have h : 0 ≤ discount H := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by simpa using hH))
    have h' : discount H < 1 := sub_lt_self _ (one_div_pos.mpr hp)
    have hη : 1 - discount H = 1 / H := sub_sub_cancel _ _
    rw [G.unique_iff h h', G.tie_iff h h', G.beaten_iff h h'.le, hη,
      lt_div_iff₀ hp, lt_div_iff₀ hr, div_eq_iff hp.ne', eq_div_iff hr.ne',
      div_lt_iff₀ hp, div_lt_iff₀ hr, mul_comm G.R H]
    exact ⟨Iff.rfl, eq_comm, Iff.rfl⟩
  · exact (G.beaten_iff zero_le_one le_rfl).mpr (by simpa using hr)

theorem unique_tie_horizon (hg : G.Gain) :
    ∃! H : ℝ, 1 ≤ H ∧ G.Tie (discount H) := by
  obtain ⟨ht, _, hcases, _⟩ := G.finite_threshold hg
  exact ⟨1 / G.R, ⟨ht.le, (hcases _ ht.le).2.1.mpr rfl⟩,
    fun H hH => (hcases H hH.1).2.1.mp hH.2⟩

end Grid

end OneMax.Threshold

