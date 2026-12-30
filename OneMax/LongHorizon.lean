import OneMax.Occupation
import OneMax.Certificate

/-! Sections 6.2–6.3. A finite-chain proof of the long-horizon bound (14).
T is any potential dominating distance. In the paper T(d)=sqrt(n*d)
and the global occupation multiplier B is O(n). -/
noncomputable section
namespace OneMax.Bellman.Model
open Finset
variable {A : Type*} (M : Model A)

theorem compare_drop (μ : ℕ → A) {γ : ℝ} (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (u v : ℕ → ℝ) (h0 : u 0 ≤ v 0)
    (huv : ∀ d, 0 < d → d ≤ M.n →
      u d - γ * M.next μ u d ≤ v d - γ * M.next μ v d) :
    ∀ d, d ≤ M.n → u d ≤ v d := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hn
    by_cases hz : d = 0
    · exact hz.symm ▸ h0
    have hd := Nat.pos_of_ne_zero hz
    have hp := OneMax.Certificate.loop_pos M hg hg' hd hn (μ d)
    have hs : (∑ k ∈ range d, M.P d (μ d) k * u k) ≤
        ∑ k ∈ range d, M.P d (μ d) k * v k := by
      apply sum_le_sum
      intro k hk
      have hk' := mem_range.mp hk
      exact mul_le_mul_of_nonneg_left (ih k hk' (hk'.le.trans hn)) (M.prob d hd hn _ k hk')
    have h := huv d hd hn
    unfold next at h
    apply le_of_mul_le_mul_left _ hp
    linarith only [h, mul_le_mul_of_nonneg_left hs hg]

theorem next_linear (μ : ℕ → A) (f g : ℕ → ℝ) (b : ℝ) (d : ℕ) :
    M.next μ (fun k => f k + b * g k) d =
      M.next μ f d + b * M.next μ g d := by
  unfold next
  have e : (∑ k ∈ range d, M.P d (μ d) k * (f k + b * g k)) =
      (∑ k ∈ range d, M.P d (μ d) k * f k) + b * ∑ k ∈ range d, M.P d (μ d) k * g k := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [e]; ring

theorem next_le (μ : ℕ → A) {u v : ℕ → ℝ} (huv : ∀ k, k ≤ M.n → u k ≤ v k)
    {d : ℕ} (hd : 0 < d) (hn : d ≤ M.n) :
    M.next μ u d ≤ M.next μ v d := by
  refine add_le_add (mul_le_mul_of_nonneg_left (huv d hn) (M.diag d hd hn _)) (sum_le_sum ?_)
  intro k hk
  have hk' := mem_range.mp hk
  exact mul_le_mul_of_nonneg_left (huv k (hk'.le.trans hn)) (M.prob d hd hn _ _ hk')

theorem next_scale (μ : ℕ → A) (f : ℕ → ℝ) (a : ℝ) (d : ℕ) :
    M.next μ (fun k => a * f k) d = a * M.next μ f d := by
  simpa [next] using M.next_linear μ (fun _ => 0) f a d

theorem eval_step {μ : ℕ → A} {J : ℕ → ℝ} (he : M.Evaluates μ J)
    {d : ℕ} (hd : 0 < d) (hn : d ≤ M.n) :
    J d = M.cost d (μ d) + M.next μ J d := by
  rw [next, ← add_assoc]
  exact (M.costStep_iff hd hn (μ d) J).mpr (he.2 d hd hn)

/-- Local comparison inequalities imply global evaluation-cost inequalities. -/
theorem potential_bounds {μ : ℕ → A} {J T : ℕ → ℝ} (hJ : M.Evaluates μ J)
    (ht : T 0 = 0) (b L : ℝ)
    (hr : ∀ k, 0 < k → k ≤ M.n → b * (T k - M.next μ T k) ≤ M.cost k (μ k))
    (hs : ∀ k, 0 < k → k ≤ M.n → M.cost k (μ k) ≤ L * (T k - M.next μ T k)) :
    ∀ d, d ≤ M.n → b * T d ≤ J d ∧ J d ≤ L * T d := by
  intro d hn
  constructor
  · apply M.compare_drop μ (γ:=1) zero_le_one le_rfl (fun k => b * T k) J
      (by simp [ht,hJ.1]) _ d hn
    intro k hk hkn
    rw [M.next_scale]
    linarith [M.eval_step hJ hk hkn, hr k hk hkn]
  · apply M.compare_drop μ (γ:=1) zero_le_one le_rfl J (fun k => L * T k)
      (by simp [ht,hJ.1]) _ d hn
    intro k hk hkn
    rw [M.next_scale]
    linarith [M.eval_step hJ hk hkn, hs k hk hkn]

/-- Theorem 1, inequality (14), before specialization of the constants.
π maximizes the discounted signal, α witnesses the good one-step ratio,
and μ may in particular minimize undiscounted cost. No assumption on
optimal actions near the target, or on the sign of V, is needed. -/
theorem long_horizon {π μ α : ℕ → A} {J K V T : ℕ → ℝ}
    {γ B L : ℝ} (hγ : 0 ≤ γ) (hg : γ ≤ 1) (hL : 0 ≤ L)
    (hT : T 0 = 0) (hV : V 0 = 0)
    (hJ : M.Evaluates π J) (hK : M.Evaluates μ K)
    (dom : ∀ k, k ≤ M.n → (k:ℝ) ≤ T k)
    (nonneg : ∀ k, 0 < k → k ≤ M.n → 0 ≤ M.cost k (π k))
    (progress : ∀ k, 0 < k → k ≤ M.n → M.next α Nat.cast k ≤ (k:ℝ))
    (good : ∀ k, 0 < k → k ≤ M.n → M.cost k (α k) ≤ L * (T k - M.next α T k))
    (occ : ∀ ν : ℕ → A, ∀ k, 0 < k → k ≤ M.n →
      M.next ν T k ≤ B * (T k - M.next ν T k))
    (eqπ : ∀ k, 0 < k → k ≤ M.n → V k =
      (k:ℝ) - M.next π Nat.cast k - M.cost k (π k) + γ * M.next π V k)
    (bell : ∀ ν : ℕ → A, ∀ k, 0 < k → k ≤ M.n →
      (k:ℝ) - M.next ν Nat.cast k - M.cost k (ν k) + γ * M.next ν V k ≤ V k) :
    ∀ d, d ≤ M.n → J d - K d ≤ (1+L) * (1-γ) * B * T d := by
  -- Bound the value from both sides before comparing policies.
  have nneg (ν : ℕ → A) {d : ℕ} (hd : 0 < d) (hn : d ≤ M.n) :
      0 ≤ M.next ν Nat.cast d := by
    have h := M.next_le ν (u := fun _ => 0) (v := Nat.cast)
      (fun k _ => Nat.cast_nonneg k) hd hn
    simpa [next] using h
  have posT (ν : ℕ → A) {k : ℕ} (hk : 0 < k) (hkn : k ≤ M.n) :
      0 ≤ M.next ν T k := (nneg ν hk hkn).trans (M.next_le ν dom hk hkn)
  have hη := sub_nonneg.mpr hg
  have vhigh : ∀ k, k ≤ M.n → V k ≤ (k:ℝ) := by
    apply M.compare_drop π hγ hg V Nat.cast (by simp [hV])
    intro k hk hkn
    linarith only [eqπ k hk hkn, nonneg k hk hkn, mul_nonneg hη (nneg π hk hkn)]
  have vlow : ∀ k, k ≤ M.n → (-L) * T k ≤ V k := by
    apply M.compare_drop α hγ hg (fun k => (-L) * T k) V (by simp [hT,hV])
    intro k hk hkn
    rw [M.next_scale]
    linarith only [bell α k hk hkn, good k hk hkn, progress k hk hkn,
      mul_nonneg (mul_nonneg hL hη) (posT α hk hkn)]
  let U := fun k : ℕ => (k:ℝ) + (-1)*V k
  have hU : U 0 = 0 := by simp [U,hV]
  have hu (ν : ℕ → A) (k : ℕ) : M.next ν U k =
      M.next ν Nat.cast k + (-1) * M.next ν V k := M.next_linear ν Nat.cast V (-1) k
  have lower : ∀ k, k ≤ M.n → J k ≤ U k + (L*(1-γ)*B) * T k := by
    apply M.compare_drop π (γ:=1) zero_le_one le_rfl J
      (fun k => U k + (L*(1-γ)*B) * T k) (by simp [hT,hU,hJ.1])
    intro k hk hkn
    rw [M.next_linear, hu]
    have e := M.next_le π vlow hk hkn
    rw [M.next_scale] at e
    dsimp only [U]
    linarith only [eqπ k hk hkn, M.eval_step hJ hk hkn,
      mul_le_mul_of_nonneg_left e hη,
      mul_le_mul_of_nonneg_left (occ π k hk hkn) (mul_nonneg hL hη)]
  have upper : ∀ k, k ≤ M.n → U k ≤ K k + ((1-γ)*B) * T k := by
    apply M.compare_drop μ (γ:=1) zero_le_one le_rfl U
      (fun k => K k + ((1-γ)*B) * T k) (by simp [hT,hU,hK.1])
    intro k hk hkn
    rw [hu μ k, M.next_linear μ K T ((1-γ)*B) k]
    have e := M.next_le μ (fun j hj => (vhigh j hj).trans (dom j hj)) hk hkn
    dsimp only [U]
    linarith only [bell μ k hk hkn, M.eval_step hK hk hkn,
      mul_le_mul_of_nonneg_left (e.trans (occ μ k hk hkn)) hη]
  intro d hn
  linarith only [lower d hn, upper d hn]

end OneMax.Bellman.Model
