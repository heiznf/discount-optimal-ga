import OneMax.Bellman
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
Finite expectations for elitist kernels. Define the total reward operator T by
triangular recursion on the distance. Its formal balance law is proved, not
assumed. T counts a whole generation (self-loops included). All potentials
used for telescoping vanish at the absorbing state.
-/
noncomputable section
namespace OneMax.Bellman.Model
open Finset
variable {A : Type*} (M : Model A) (μ : ℕ → A)

/-- One-step conditional expectation, with the self-loop written separately. -/
def next (f : ℕ → ℝ) (d : ℕ) : ℝ :=
  M.P d (μ d) d * f d + ∑ k ∈ range d, M.P d (μ d) k * f k

/-- Total from an initial state d. Recursion only calls strictly smaller states. -/
def total (f : ℕ → ℝ) (d : ℕ) : ℝ :=
  if d = 0 then 0 else
    (f d + ∑ k ∈ (range d).attach, M.P d (μ d) k.val *
      total f k.val) / M.s d (μ d)
termination_by d
decreasing_by exact mem_range.mp k.property

@[simp] theorem total_zero (f : ℕ → ℝ) : M.total μ f 0 = 0 := by
  rw [total, if_pos rfl]

theorem total_step (f : ℕ → ℝ) {d : ℕ} (hd : 0 < d) :
    M.total μ f d =
      (f d + ∑ k ∈ range d, M.P d (μ d) k * M.total μ f k) / M.s d (μ d) := by
  rw [total, if_neg hd.ne']
  rw [← Finset.sum_attach (range d) (fun k => M.P d (μ d) k * M.total μ f k)]

theorem cost_evaluates : M.Evaluates μ (M.total μ (fun d => M.cost d (μ d))) := by
  exact ⟨M.total_zero _ _, fun d hd _ => M.total_step _ _ hd⟩

theorem total_linear (f g : ℕ → ℝ) (a b : ℝ) (d : ℕ) :
    M.total μ (fun k => a * f k + b * g k) d =
      a * M.total μ f d + b * M.total μ g d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hz : d = 0
    · simp [hz]
    have hd : 0 < d := Nat.pos_of_ne_zero hz
    rw [M.total_step μ _ hd, M.total_step μ f hd, M.total_step μ g hd]
    have hsum : (∑ k ∈ range d, M.P d (μ d) k *
          M.total μ (fun i => a * f i + b * g i) k) =
        a * (∑ k ∈ range d, M.P d (μ d) k * M.total μ f k) +
        b * (∑ k ∈ range d, M.P d (μ d) k * M.total μ g k) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro k hk
      rw [ih k (mem_range.mp hk)]
      ring
    rw [hsum]
    ring

theorem total_mono {f g : ℕ → ℝ} {d : ℕ} (hn : d ≤ M.n)
    (h : ∀ k, 0 < k → k ≤ d → f k ≤ g k) :
    M.total μ f d ≤ M.total μ g d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hz : d = 0
    · simp [hz]
    have hd : 0 < d := Nat.pos_of_ne_zero hz
    rw [M.total_step μ f hd, M.total_step μ g hd]
    apply div_le_div_of_nonneg_right _ (M.progress d hd hn (μ d)).le
    refine add_le_add (h d hd le_rfl) (sum_le_sum ?_)
    intro k hk
    have hkd := mem_range.mp hk
    exact mul_le_mul_of_nonneg_left
      (ih k hkd (hkd.le.trans hn) (fun j h₁ h₂ => h j h₁ (h₂.trans hkd.le)))
      (M.prob d hd hn (μ d) k hkd)

/-- Uniqueness and the balance law, also valid at discount one. -/
theorem poisson {f V : ℕ → ℝ} (hz : V 0 = 0)
    (h : ∀ k, 0 < k → k ≤ M.n → V k = f k + M.next μ V k)
    {d : ℕ} (hn : d ≤ M.n) : M.total μ f d = V d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h0 : d = 0
    · simp [h0, hz]
    have hd : 0 < d := Nat.pos_of_ne_zero h0
    have hmass : M.s d (μ d) + M.P d (μ d) d = 1 := M.mass d hd hn _
    have hv := h d hd hn
    unfold next at hv
    rw [M.total_step μ f hd]
    have hs : (∑ k ∈ range d, M.P d (μ d) k * M.total μ f k) =
        ∑ k ∈ range d, M.P d (μ d) k * V k := by
      apply sum_congr rfl
      intro k hk
      have hk' := mem_range.mp hk
      rw [ih k hk' (hk'.le.trans hn)]
    have hp : 0 < M.s d (μ d) := M.progress d hd hn _
    rw [hs, div_eq_iff hp.ne']
    change _ = V d * M.s d (μ d)
    linarith [congrArg (fun x : ℝ => V d * x) hmass]

theorem telescope {V : ℕ → ℝ} (hz : V 0 = 0) {d : ℕ} (hn : d ≤ M.n) :
    M.total μ (fun k => V k - M.next μ V k) d = V d :=
  M.poisson μ hz (fun _ _ _ => by ring) hn

/-- Equation (24), conditional on any initial distance. Averaging is linear. -/
theorem performance_difference {V : ℕ → ℝ} (hz : V 0 = 0) {d : ℕ} (hn : d ≤ M.n)
    (opt : ℝ) :
    M.total μ (fun k => M.cost k (μ k)) d - opt =
      (V d - opt) + M.total μ (fun k => M.cost k (μ k) + M.next μ V k - V k) d := by
  have ht := M.total_linear μ (fun k => M.cost k (μ k))
    (fun k => V k - M.next μ V k) 1 (-1) d
  rw [M.telescope μ hz hn] at ht
  have he : (fun k => 1 * M.cost k (μ k) + (-1) * (V k - M.next μ V k)) =
      (fun k => M.cost k (μ k) + M.next μ V k - V k) := by funext; ring
  rw [he] at ht
  linarith

/-- Sections 6.3 and 6.4. V may be the value of any policy satisfying its
    Bellman equality. The progress signal is d minus the next distance. -/
theorem cost_identity {V : ℕ → ℝ} {γ : ℝ} (hz : V 0 = 0)
    (hv : ∀ k, 0 < k → k ≤ M.n →
      V k = (k : ℝ) - M.next μ Nat.cast k - M.cost k (μ k) + γ * M.next μ V k)
    {d : ℕ} (hn : d ≤ M.n) :
    M.total μ (fun k => M.cost k (μ k)) d =
      d - V d - (1-γ) * M.total μ (M.next μ V) d := by
  let net := fun k => M.cost k (μ k) + (1-γ) * M.next μ V k
  have h : M.total μ net d = (d : ℝ) - V d := by
    apply M.poisson μ (V := fun k => (k : ℝ) - V k) (by simp [hz]) _ hn
    intro k hk hkn
    have e : M.next μ (fun j => (j : ℝ) - V j) k =
        M.next μ Nat.cast k - M.next μ V k := by
      simp only [next, mul_sub, sum_sub_distrib]
      ring
    rw [e]
    unfold net
    linarith [hv k hk hkn]
  have ht := M.total_linear μ (fun k => M.cost k (μ k)) (M.next μ V) 1 (1-γ) d
  simp only [one_mul] at ht
  change M.total μ net d = _ at ht
  linarith

/-- Eq. (15). The lower bound -H includes the value at absorption. -/
theorem extra_cost {V : ℕ → ℝ} {γ H : ℝ} (hz : V 0 = 0)
    (hv : ∀ k, 0 < k → k ≤ M.n →
      V k = (k : ℝ) - M.next μ Nat.cast k - M.cost k (μ k) + γ * M.next μ V k)
    (hl : ∀ k, k ≤ M.n → -H ≤ V k) (hγ : γ ≤ 1) (hh : (1-γ)*H = 1)
    {d : ℕ} (hn : d ≤ M.n) :
    M.total μ (fun k => M.cost k (μ k) - 1) d ≤ d + H := by
  have hcmp : M.total μ (fun k => M.cost k (μ k) - 1) d ≤
      M.total μ (fun k => 1 * M.cost k (μ k) + (1-γ) * M.next μ V k) d := by
    apply M.total_mono μ hn
    intro k hk hkd
    have hkn := hkd.trans hn
    have hl' : -H ≤ M.next μ V k := by
      have hdiag : 0 ≤ M.P k (μ k) k := M.diag k hk hkn _
      have hs : (∑ j ∈ range k, M.P k (μ k) j * (-H)) ≤
          ∑ j ∈ range k, M.P k (μ k) j * V j := by
        apply sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_left (hl j ((mem_range.mp hj).le.trans hkn))
          (M.prob k hk hkn _ _ (mem_range.mp hj))
      rw [← sum_mul] at hs
      unfold next
      linarith [mul_le_mul_of_nonneg_left (hl k hkn) hdiag,
        congrArg (fun x : ℝ => x * (-H)) (M.mass k hk hkn (μ k))]
    linarith [mul_le_mul_of_nonneg_left hl' (sub_nonneg.mpr hγ)]
  rw [M.total_linear μ (fun k => M.cost k (μ k)) (M.next μ V) 1 (1-γ) d] at hcmp
  linarith [M.cost_identity μ hz hv hn, hl d hn]

end OneMax.Bellman.Model
