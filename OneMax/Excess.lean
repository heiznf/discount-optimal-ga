import OneMax.Potential

/-! The long-horizon conclusion with explicit constants, in terms of
    one-generation progress bounds as in Lemma 1. -/
noncomputable section
namespace OneMax.Bellman.Model
open Real
variable {A : Type*} (M : Model A)

/-- Equation (14), compared to *any* stationary deterministic competitor μ.
At γ=1 this proves J ≤ K without an additional limit argument. -/
theorem excess_from_gain {π μ α : ℕ → A} {J K V : ℕ → ℝ}
    {γ a b : ℝ} (hγ : 0 ≤ γ) (hg : γ ≤ 1) (ha : 0 < a) (hb : 0 < b)
    (hV : V 0 = 0) (hJ : M.Evaluates π J) (hK : M.Evaluates μ K)
    (nonneg : ∀ k, 0 < k → k ≤ M.n → 0 ≤ M.cost k (π k))
    (gain : ∀ ν : ℕ → A, ∀ k, 0 < k → k ≤ M.n →
      a*((k:ℝ)/M.n) ≤ (k:ℝ) - M.next ν Nat.cast k)
    (covered : ∀ k, 0 < k → k ≤ M.n →
      b*M.cost k (α k)*√((k:ℝ)/M.n) ≤ (k:ℝ) - M.next α Nat.cast k)
    (eqπ : ∀ k, 0 < k → k ≤ M.n → V k =
      (k:ℝ) - M.next π Nat.cast k - M.cost k (π k) + γ * M.next π V k)
    (bell : ∀ ν : ℕ → A, ∀ k, 0 < k → k ≤ M.n →
      (k:ℝ) - M.next ν Nat.cast k - M.cost k (ν k) + γ * M.next ν V k ≤ V k) :
    ∀ d, d ≤ M.n → J d - K d ≤
      (1 + 2/b) * (1-γ) * (2*M.n/a) * √((M.n:ℝ)*d) := by
  refine M.long_horizon (α:=α) (T:=M.T) hγ hg (by positivity : 0 ≤ 2/b)
    (by simp [T]) hV hJ hK (fun _ hk => M.dominates hk) nonneg ?_ ?_ ?_ eqπ bell
  · intro k hk hn
    exact sub_nonneg.mp ((show 0 ≤ a*((k:ℝ)/M.n) by positivity).trans (gain α k hk hn))
  · exact fun k hk hn => M.good_step α hk hn hb (covered k hk hn)
  · exact fun ν k hk hn => M.time_factor ν hk hn ha (gain ν k hk hn)

/-- Section 6.4. Multiply the Bellman inequality by the one-step
    loss coefficient and use γ ≤ 1. The constants are rational. -/
theorem action_cap {H γ m c V future reward : ℝ}
    (hp : 0 ≤ H) (hg : 0 ≤ γ) (hg1 : γ ≤ 1) (h0 : -H ≤ V)
    (h1 : future ≤ 0.6 * H) (hm : 2 ≤ m)
    (hr : reward ≤ -0.26*m) (hv : V = reward + γ*future)
    (hc : c ≤ 2*m) : m ≤ 7*H ∧ c ≤ 14*H := by
  have hf := mul_le_mul_of_nonneg_left h1 hg
  have hh := mul_le_mul_of_nonneg_right hg1 hp
  constructor <;> linarith

end OneMax.Bellman.Model
