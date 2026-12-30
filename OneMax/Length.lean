import OneMax.KernelBounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
Section 3.1. Binomial generating function conditional on positive length
and the evaluation cost after excluding crossover copies of the parents.
-/
noncomputable section
namespace OneMax.Length
open Finset OneMax.KernelBounds

/-- Subtracting the k=0 atom conditions the binomial generating function
    on a strictly positive length. The normalizer must be nonzero. -/
def pgf (n : ℕ) (p t : ℝ) : ℝ :=
  ((∑ k ∈ range (n+1), p^k * (1-p)^(n-k) * (n.choose k:ℝ) * t^k)
    - (1-p)^n) / (1-(1-p)^n)

theorem generating (n : ℕ) (p t : ℝ) :
    pgf n p t = ((1-p+p*t)^n - (1-p)^n) / (1-(1-p)^n) := by
  unfold pgf
  rw [add_comm (1-p) (p*t), add_pow]
  congr 2
  apply sum_congr rfl
  intro k _
  rw [mul_pow]
  ring

theorem normalized {n : ℕ} {m : ℝ} (hq : 0 < q n m) : pgf n (m/n) 1 = 1 := by
  rw [generating, mul_one, sub_add_cancel, one_pow]
  exact div_self hq.ne'

/-- Conditional on a positive length k, a crossover copy of the parent
    has probability (1-1/m)^k and a copy of the mutant has probability
    (1/m)^k. The two events are disjoint. Equation (1) results. -/
theorem evaluation_cost {n : ℕ} {m : ℝ} (hn : 0 < n) (hm : 0 < m)
    (hq : 0 < q n m) :
    m + m * (1 - pgf n (m/n) (1-1/m) - pgf n (m/n) (1/m)) = cost n m := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have a : 1 - m/n + m/n*(1-1/m) = 1 - 1/(n:ℝ) := by field_simp; ring
  have b : 1 - m/n + m/n*(1/m) = 1 - (m-1)/(n:ℝ) := by field_simp; ring
  rw [generating, generating, a, b]
  have alg (x y z : ℝ) (hz : 0 < 1-z) :
      m + m * (1 - (x-z)/(1-z) - (y-z)/(1-z)) = m * (2-x-y)/(1-z) := by
    field_simp
    ring
  exact alg (omega n 1) (omega n (m-1)) (omega n m) hq

end OneMax.Length
