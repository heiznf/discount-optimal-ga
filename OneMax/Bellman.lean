import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sections 7.2–7.3. A row is indexed by the *next distance* k, so its
    paper index is g = d - k. No density or independence assumption is used. -/
noncomputable section
namespace OneMax.Bellman
open Finset

variable {A : Type*}

/-- The envelope of the original one-step returns, before removing self-loops. -/
def OptimalAt (γ : ℝ) (num loop : A → ℝ) (v : ℝ) : Prop :=
  (∀ a, num a + γ * loop a * v ≤ v) ∧ ∃ a, num a + γ * loop a * v = v

/-- Equation (21), including the reverse implication and attainment.
    Instantiate num with the weighted strict-improvement terms less the cost.
    The loop term is P_m(d,0) in the gain convention of the paper. -/
theorem eliminateLoop {γ v : ℝ} (num loop : A → ℝ)
    (hγ : 0 ≤ γ) (h1 : γ ≤ 1) (hL : ∀ a, loop a < 1) :
    OptimalAt γ num loop v ↔
      IsGreatest (Set.range (fun a => num a / (1 - γ + γ * (1 - loop a)))) v := by
  have hp (a : A) : 0 < 1 - γ + γ * (1 - loop a) := by
    rcases hγ.eq_or_lt with h | h
    · rw [← h]; norm_num
    · have hx := mul_pos h (sub_pos.mpr (hL a))
      linarith
  constructor
  · rintro ⟨hu, a, ha⟩
    refine ⟨⟨a, (div_eq_iff (hp a).ne').mpr ?_⟩, ?_⟩
    · linarith
    · rintro _ ⟨b, rfl⟩
      exact (div_le_iff₀ (hp b)).mpr (by linarith [hu b])
  · rintro ⟨⟨a, ha⟩, hu⟩
    refine ⟨fun b => ?_, a, ?_⟩
    · have h : num b / (1 - γ + γ * (1 - loop b)) ≤ v := hu ⟨b, rfl⟩
      linarith [(div_le_iff₀ (hp b)).mp h]
    · change num a / (1 - γ + γ * (1 - loop a)) = v at ha
      linarith [(div_eq_iff (hp a).ne').mp ha]

/-- Equation (22), valid without independence between cost and next state. -/
theorem costLoop {c q v t : ℝ} (hq : q < 1) :
    v = c + q * v + t ↔ v = (c + t) / (1-q) := by
  rw [eq_div_iff (sub_pos.mpr hq).ne']
  constructor <;> intro h <;> linarith

/-- A finite, elitist, positive-progress transition kernel.
    Costs are means conditional on the current state and action. -/
structure Model (A : Type*) where
  n : ℕ
  P : ℕ → A → ℕ → ℝ
  cost : ℕ → A → ℝ
  prob : ∀ d, 0 < d → d ≤ n → ∀ a k, k < d → 0 ≤ P d a k
  diag : ∀ d, 0 < d → d ≤ n → ∀ a, 0 ≤ P d a d
  progress : ∀ d, 0 < d → d ≤ n → ∀ a, 0 < ∑ k ∈ range d, P d a k
  mass : ∀ d, 0 < d → d ≤ n → ∀ a, (∑ k ∈ range d, P d a k) + P d a d = 1

namespace Model
variable (M : Model A)

def s (d : ℕ) (a : A) := ∑ k ∈ range d, M.P d a k

def step (d : ℕ) (a : A) (J : ℕ → ℝ) :=
  (M.cost d a + ∑ k ∈ range d, M.P d a k * J k) / M.s d a

def Evaluates (μ : ℕ → A) (J : ℕ → ℝ) : Prop :=
  J 0 = 0 ∧ ∀ d, 0 < d → d ≤ M.n → J d = M.step d (μ d) J

/-- First-hit probabilities in the chain with self-loops removed. -/
def HitsOne (μ : ℕ → A) (p : ℕ → ℝ) : Prop :=
  p 0 = 0 ∧ p 1 = 1 ∧ ∀ d, 1 < d → d ≤ M.n →
    p d = (∑ k ∈ range d, M.P d (μ d) k * p k) / M.s d (μ d)

theorem costStep_iff {d : ℕ} (hd : 0 < d) (hn : d ≤ M.n) (a : A) (J : ℕ → ℝ) :
    J d = M.cost d a + M.P d a d * J d + (∑ k ∈ range d, M.P d a k * J k)
      ↔ J d = M.step d a J := by
  have h : M.s d a + M.P d a d = 1 := M.mass d hd hn a
  have hp : 0 < M.s d a := M.progress d hd hn a
  rw [costLoop (by linarith : M.P d a d < 1), show 1 - M.P d a d = M.s d a by linarith]
  rfl

/-- Equation (23), pointwise. The factorization follows by strong induction,
    including paths that skip distance one. -/
theorem singleSwitch {μ ν : ℕ → A} {J K p : ℕ → ℝ}
    (hJ : M.Evaluates μ J) (hK : M.Evaluates ν K) (hp : M.HitsOne μ p)
    (hs : ∀ d, 1 < d → d ≤ M.n → μ d = ν d) :
    ∀ d, d ≤ M.n → J d - K d = p d * (J 1 - K 1) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hn
    by_cases hz : d = 0
    · subst d; simp [hJ.1, hK.1, hp.1]
    by_cases ho : d = 1
    · subst d; simp [hp.2.1]
    have hd : 1 < d := by omega
    rw [hJ.2 d (by omega) hn, hK.2 d (by omega) hn, ← hs d hd hn, hp.2.2 d hd hn]
    unfold step
    rw [← sub_div, add_sub_add_left_eq_sub, ← sum_sub_distrib,
      div_mul_eq_mul_div, sum_mul]
    congr 1
    apply sum_congr rfl
    intro k hk
    have h := mem_range.mp hk
    rw [← mul_sub, ih k h (by omega), mul_assoc]

def mean (w J : ℕ → ℝ) : ℝ := ∑ d ∈ range (M.n + 1), w d * J d

theorem singleSwitchMean {μ ν : ℕ → A} {J K p : ℕ → ℝ}
    (hJ : M.Evaluates μ J) (hK : M.Evaluates ν K) (hp : M.HitsOne μ p)
    (hs : ∀ d, 1 < d → d ≤ M.n → μ d = ν d) (w : ℕ → ℝ) :
    M.mean w J - M.mean w K = M.mean w p * (J 1 - K 1) := by
  unfold mean
  rw [← sum_sub_distrib, sum_mul]
  apply sum_congr rfl
  intro d hd
  rw [← mul_sub, M.singleSwitch hJ hK hp hs d (Nat.lt_succ_iff.mp (mem_range.mp hd)), mul_assoc]

end Model
end OneMax.Bellman
