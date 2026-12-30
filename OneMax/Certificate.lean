import OneMax.Bellman

/-!
Appendix B.2. A deterministic check for finite elitist chains. The state is
the remaining distance, and the transition mass at k represents gain d − k.
All residuals below refer to the full row, including the self-loop. The
argument uses finite induction, so the case γ = 1 requires no extrapolation.
-/
noncomputable section
namespace OneMax.Certificate

open Finset OneMax.Bellman

set_option autoImplicit false
variable {A : Type*} (M : Model A)

def tail (d : ℕ) (a : A) (v : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range d, M.P d a k * v k

def expect (d : ℕ) (a : A) (v : ℕ → ℝ) : ℝ :=
  M.P d a d * v d + tail M d a v

/-- With one-step mean reward R this is the signed deviation in B.2.
For the cost calculation, use R = M.cost and γ = 1. -/
def residual (γ : ℝ) (R : ℕ → A → ℝ) (v : ℕ → ℝ) (d : ℕ) (a : A) : ℝ :=
  R d a + γ * expect M d a v - v d

def Exact (γ : ℝ) (R : ℕ → A → ℝ) (μ : ℕ → A) (V : ℕ → ℝ) : Prop :=
  V 0 = 0 ∧ ∀ d, 0 < d → d ≤ M.n → residual M γ R V d (μ d) = 0

/-- A supersolution for the accumulated discounted number of steps. -/
def Barrier (γ : ℝ) (μ : ℕ → A) (B : ℕ → ℝ) : Prop :=
  (∀ d, 0 ≤ B d) ∧ ∀ d, 0 < d → d ≤ M.n → 1 + γ * expect M d (μ d) B ≤ B d

theorem loop_pos {γ : ℝ} (hg : 0 ≤ γ) (hg1 : γ ≤ 1)
    {d : ℕ} (hd : 0 < d) (hn : d ≤ M.n) (a : A) : 0 < 1-γ*M.P d a d := by
  have hm := M.mass d hd hn a
  have hp := M.progress d hd hn a
  by_cases h : γ = 0
  · simp [h]
  have hpos : 0 < γ := lt_of_le_of_ne hg (Ne.symm h)
  have h1 := mul_pos hpos hp
  have h2 := congrArg (fun x : ℝ => γ*x) hm
  linarith only [hg1, h1, h2]

theorem tail_bound {d : ℕ} (hd : 0 < d) (hn : d ≤ M.n) (a : A)
    (u v B : ℕ → ℝ) (ρ : ℝ)
    (h : ∀ k, k < d → u k - v k ≤ ρ * B k) :
    tail M d a u - tail M d a v ≤ ρ * tail M d a B := by
  unfold tail
  rw [← sum_sub_distrib, mul_sum]
  apply sum_le_sum
  intro k hk
  have hk' := mem_range.mp hk
  rw [← mul_sub, mul_left_comm ρ]
  exact mul_le_mul_of_nonneg_left (h k hk') (M.prob d hd hn a k hk')

/-- Discrete comparison with signed residual errors. No norm contraction is
assumed. The strict-progress assumption of Model gives the positive divisor. -/
theorem compare_with_error {γ ρ : ℝ} (R : ℕ → A → ℝ) (μ : ℕ → A)
    (u v B : ℕ → ℝ) (hg : 0 ≤ γ) (hg1 : γ ≤ 1) (hr : 0 ≤ ρ)
    (hB : Barrier M γ μ B) (h0 : u 0 ≤ v 0)
    (h : ∀ d, 0 < d → d ≤ M.n →
      residual M γ R v d (μ d) - residual M γ R u d (μ d) ≤ ρ) :
    ∀ d, d ≤ M.n → u d - v d ≤ ρ * B d := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hn
    by_cases z : d = 0
    · subst d
      exact (sub_nonpos.mpr h0).trans (mul_nonneg hr (hB.1 0))
    have hd : 0 < d := by omega
    have hs := tail_bound M hd hn (μ d) u v B ρ
      (fun k hk => ih k hk (by omega))
    have h1 := mul_le_mul_of_nonneg_left hs hg
    have h2 := mul_le_mul_of_nonneg_left (hB.2 d hd hn) hr
    have h3 := h d hd hn
    unfold residual expect at h3
    unfold expect at h2
    apply le_of_mul_le_mul_left _ (loop_pos M hg hg1 hd hn (μ d))
    linarith only [h1,h2,h3]

theorem constant_expect {d : ℕ} (hd : 0 < d) (hn : d ≤ M.n)
    (a : A) (b : ℝ) : expect M d a (fun _ => b) = b := by
  unfold expect tail
  rw [← sum_mul, ← add_mul, add_comm, M.mass d hd hn a, one_mul]

/-- Either n / p or 1 / (1−γ) can bound the error multiplier. The disjunction
admits any upward rounding, including the minimum of the two integer bounds. -/
theorem choose_barrier {γ p L : ℝ} (μ : ℕ → A)
    (hg : 0 ≤ γ) (hg1 : γ ≤ 1) (hp : 0 < p) (hL : 0 ≤ L)
    (progress : ∀ d, 0 < d → d ≤ M.n → p ≤ M.s d (μ d))
    (cap : (M.n : ℝ) ≤ L*p ∨ 1 ≤ (1-γ)*L) :
    ∃ B : ℕ → ℝ, Barrier M γ μ B ∧ ∀ d, d ≤ M.n → B d ≤ L := by
  rcases cap with ht|hh
  · let B := fun d : ℕ => (d : ℝ) / p
    refine ⟨B, ⟨fun d => div_nonneg (Nat.cast_nonneg d) hp.le, ?_⟩, ?_⟩
    · intro d hd hn
      have h1 : tail M d (μ d) B ≤ M.s d (μ d) * (((d : ℝ)-1)/p) := by
        unfold tail Model.s
        rw [sum_mul]
        apply sum_le_sum
        intro k hk
        have hk' : k+1 ≤ d := mem_range.mp hk
        have hf : (k : ℝ) + 1 ≤ d := by exact_mod_cast hk'
        apply mul_le_mul_of_nonneg_left _ (M.prob d hd hn (μ d) k hk')
        exact div_le_div_of_nonneg_right (by linarith) hp.le
      have hm : M.s d (μ d) + M.P d (μ d) d = 1 := M.mass d hd hn (μ d)
      have h2 : expect M d (μ d) B ≤ B d - 1 := by
        unfold expect
        apply (add_le_add le_rfl h1).trans
        unfold B
        rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_sub_one hp.ne']
        apply div_le_div_of_nonneg_right _ hp.le
        linarith only [congrArg (fun x : ℝ => (d : ℝ)*x) hm, progress d hd hn]
      have h3 : 1 ≤ B d := by
        apply (le_div_iff₀ hp).mpr
        have h4 : (1 : ℝ) ≤ d := by exact_mod_cast hd
        have hp' := progress d hd hn
        have h6 : M.s d (μ d) ≤ 1 := by
          linarith only [hm, M.diag d hd hn (μ d)]
        linarith
      have h4 := (mul_le_mul_of_nonneg_left h2 hg).trans
        (mul_le_of_le_one_left (sub_nonneg.mpr h3) hg1)
      linarith
    · intro d hn
      exact (div_le_iff₀ hp).mpr ((Nat.cast_le.mpr hn).trans ht)
  · refine ⟨fun _ => L, ⟨fun _ => hL, ?_⟩, fun _ _ => le_rfl⟩
    intro d hd hn
    rw [constant_expect M hd hn]
    linarith

/-- Residual-to-value estimate in B.2, including undiscounted costs. -/
theorem value_bound {γ p L ρ : ℝ} {R : ℕ → A → ℝ} {μ : ℕ → A}
    {V v : ℕ → ℝ} (hg : 0 ≤ γ) (hg1 : γ ≤ 1) (hp : 0 < p)
    (hL : 0 ≤ L) (hr : 0 ≤ ρ)
    (progress : ∀ d, 0 < d → d ≤ M.n → p ≤ M.s d (μ d))
    (cap : (M.n : ℝ) ≤ L*p ∨ 1 ≤ (1-γ)*L)
    (hV : Exact M γ R μ V) (hv : v 0 = 0)
    (chosen : ∀ d, 0 < d → d ≤ M.n → |residual M γ R v d (μ d)| ≤ ρ) :
    ∀ d, d ≤ M.n → |V d - v d| ≤ L*ρ := by
  obtain ⟨B,hB,ht⟩ := choose_barrier M μ hg hg1 hp hL progress cap
  have h1 := compare_with_error M R μ V v B hg hg1 hr hB
    (le_of_eq (hV.1.trans hv.symm)) (fun d hd hn => by
      rw [hV.2 d hd hn, sub_zero]; exact (abs_le.mp (chosen d hd hn)).2)
  have h2 := compare_with_error M R μ v V B hg hg1 hr hB
    (le_of_eq (hv.trans hV.1.symm)) (fun d hd hn => by
      rw [hV.2 d hd hn]; linarith only [(abs_le.mp (chosen d hd hn)).1])
  intro d hn
  have hb := mul_le_mul_of_nonneg_left (ht d hn) hr
  exact abs_le.mpr ⟨by linarith only [h2 d hn, hb], by linarith only [h1 d hn, hb]⟩

theorem expect_upper {d : ℕ} (hd : 0 < d) (hn : d ≤ M.n) (a : A)
    (u v : ℕ → ℝ) (b : ℝ) (h : ∀ k, k ≤ d → u k - v k ≤ b) :
    expect M d a u - expect M d a v ≤ b := by
  have h1 := tail_bound M hd hn a u v (fun _ => b) 1 (fun k hk => by
    rw [one_mul]; exact h k hk.le)
  have h2 := mul_le_mul_of_nonneg_left (h d le_rfl) (M.diag d hd hn a)
  have h3 := constant_expect M hd hn a b
  unfold expect at h3 ⊢
  linarith only [h1,h2,h3]

/-- Lower bound on the loss from a different first action followed by μ. -/
theorem deviation_bound {γ p L ρ u : ℝ} {R : ℕ → A → ℝ} {μ : ℕ → A}
    {V v : ℕ → ℝ} (hg : 0 ≤ γ) (hg1 : γ ≤ 1) (hp : 0 < p)
    (hL : 0 ≤ L) (hr : 0 ≤ ρ)
    (progress : ∀ d, 0 < d → d ≤ M.n → p ≤ M.s d (μ d))
    (cap : (M.n : ℝ) ≤ L*p ∨ 1 ≤ (1-γ)*L)
    (hV : Exact M γ R μ V) (hv : v 0 = 0)
    (chosen : ∀ d, 0 < d → d ≤ M.n → |residual M γ R v d (μ d)| ≤ ρ)
    (other : ∀ d, 0 < d → d ≤ M.n → ∀ a, a ≠ μ d → residual M γ R v d a ≤ u) :
    ∀ d, 0 < d → d ≤ M.n → ∀ a, a ≠ μ d →
      -u - 2*L*ρ ≤ -residual M γ R V d a := by
  have err := value_bound M hg hg1 hp hL hr progress cap hV hv chosen
  intro d hd hn a ha
  have he := expect_upper M hd hn a V v (L*ρ)
    (fun k hk => (abs_le.mp (err k (hk.trans hn))).2)
  have hb := (mul_le_mul_of_nonneg_left he hg).trans
    (mul_le_of_le_one_left (mul_nonneg hL hr) hg1)
  have ho := other d hd hn a ha
  unfold residual at ho ⊢
  linarith only [ho, hb, (abs_le.mp (err d hn)).1]

/-- From a positive margin at every alternative to policy comparison. -/
theorem strict_comparison {γ : ℝ} {R : ℕ → A → ℝ} {μ : ℕ → A}
    {V : ℕ → ℝ} (hg : 0 ≤ γ) (hg1 : γ ≤ 1)
    (hV : Exact M γ R μ V)
    (strict : ∀ d, 0 < d → d ≤ M.n → ∀ a, a ≠ μ d → residual M γ R V d a < 0)
    (π : ℕ → A) (W : ℕ → ℝ) (hW : Exact M γ R π W) :
    (∀ d, d ≤ M.n → W d ≤ V d) ∧
    (∀ d, 0 < d → d ≤ M.n → π d ≠ μ d → W d < V d) := by
  have h : ∀ d, 0 < d → d ≤ M.n → residual M γ R V d (π d) ≤ 0 := by
    intro d hd hn
    by_cases ha : π d = μ d
    · rw [ha, hV.2 d hd hn]
    exact (strict d hd hn _ ha).le
  have dom : ∀ d, d ≤ M.n → W d ≤ V d := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro hn
      by_cases hz : d = 0
      · subst d; rw [hW.1,hV.1]
      have hd : 0 < d := by omega
      have ht := tail_bound M hd hn (π d) W V (fun _ => 0) 0 (fun k hk => by
        simp only [zero_mul, sub_nonpos]; exact ih k hk (by omega))
      rw [zero_mul] at ht
      have hb := mul_nonpos_of_nonneg_of_nonpos hg ht
      have he := hW.2 d hd hn
      have hv := h d hd hn
      unfold residual expect at he hv
      apply le_of_mul_le_mul_left _ (loop_pos M hg hg1 hd hn (π d))
      linarith only [he,hv,hb]
  refine ⟨dom, ?_⟩
  intro d hd hn ha
  have he := expect_upper M hd hn (π d) W V 0
    (fun k hk => sub_nonpos.mpr (dom k (hk.trans hn)))
  have hb := mul_nonpos_of_nonneg_of_nonpos hg he
  have hq := hW.2 d hd hn
  have hv := strict d hd hn _ ha
  unfold residual at hv hq
  linarith only [hv, hq, hb]

/-- Existence of the exact evaluation vector. Self-loops are eliminated while
extending the vector one distance at a time. This includes γ = 1. -/
theorem exact_exists {γ : ℝ} (R : ℕ → A → ℝ) (μ : ℕ → A)
    (hg : 0 ≤ γ) (hg1 : γ ≤ 1) : ∃ V, Exact M γ R μ V := by
  suffices aux : ∀ N, N ≤ M.n → ∃ V : ℕ → ℝ, V 0 = 0 ∧
      ∀ d, 0 < d → d ≤ N → residual M γ R V d (μ d) = 0 from aux M.n le_rfl
  intro N
  induction N with
  | zero =>
    intro _
    exact ⟨fun _ => 0, rfl, fun d hd hn => by omega⟩
  | succ k ih =>
    intro hn
    obtain ⟨U,hu,hU⟩ := ih (by omega)
    let a := μ (k+1)
    let x := (R (k+1) a + γ * tail M (k+1) a U) / (1-γ*M.P (k+1) a (k+1))
    let V := fun i : ℕ => if i = k+1 then x else U i
    have holds : ∀ j, j ≤ k → V j = U j := by
      intro j hj
      simp [V, show j ≠ k+1 by omega]
    have tails (d : ℕ) (hd : d ≤ k+1) (b : A) : tail M d b V = tail M d b U := by
      apply sum_congr rfl
      intro j hj
      have hlt := mem_range.mp hj
      rw [holds j (by omega)]
    refine ⟨V, (holds 0 (Nat.zero_le k)).trans hu, ?_⟩
    intro d hd hk
    unfold residual expect
    rw [tails d hk]
    by_cases he : d = k+1
    · subst d
      have hx : x * (1 - γ*M.P (k+1) a (k+1)) = R (k+1) a + γ * tail M (k+1) a U :=
        div_mul_cancel₀ _ (loop_pos M hg hg1 hd hn a).ne'
      rw [show V (k+1) = x by simp [V]]
      change R (k+1) a + γ * (M.P (k+1) a (k+1) * x + tail M (k+1) a U) - x = 0
      linarith only [hx]
    · rw [holds d (by omega)]
      exact hU d hd (by omega)

/-- Appendix B.2. The only numerical premises are bounds on the actual
residuals at the trial vector, a lower progress probability, a valid cap and
a positive margin. No exact value vector is required as input. -/
theorem certify {γ p L ρ u : ℝ} {R : ℕ → A → ℝ} {μ : ℕ → A}
    {v : ℕ → ℝ} (hg : 0 ≤ γ) (hg1 : γ ≤ 1) (hp : 0 < p)
    (hL : 0 ≤ L) (hr : 0 ≤ ρ)
    (progress : ∀ d, 0 < d → d ≤ M.n → p ≤ M.s d (μ d))
    (cap : (M.n : ℝ) ≤ L*p ∨ 1 ≤ (1-γ)*L) (hv : v 0 = 0)
    (chosen : ∀ d, 0 < d → d ≤ M.n → |residual M γ R v d (μ d)| ≤ ρ)
    (other : ∀ d, 0 < d → d ≤ M.n → ∀ a, a ≠ μ d → residual M γ R v d a ≤ u)
    (margin : 0 < -u - 2*L*ρ) :
    ∃ V, Exact M γ R μ V ∧
      (∀ d, 0 < d → d ≤ M.n → ∀ a, a ≠ μ d →
        -u - 2*L*ρ ≤ -residual M γ R V d a) ∧
      ∀ π W, Exact M γ R π W →
        (∀ d, d ≤ M.n → W d ≤ V d) ∧
        (∀ d, 0 < d → d ≤ M.n → π d ≠ μ d → W d < V d) := by
  obtain ⟨V,hV⟩ := exact_exists M R μ hg hg1
  have deviation := deviation_bound M hg hg1 hp hL hr progress cap hV hv chosen other
  refine ⟨V,hV,deviation,strict_comparison M hg hg1 hV ?_⟩
  intro d hd hn a ha
  exact neg_pos.mp (margin.trans_le (deviation d hd hn a ha))

/-- The undiscounted mean cost lies within L times its uniform residual
tolerance, for every normalized nonnegative initial distribution. -/
theorem cost_enclosure {p L ρ : ℝ} {μ : ℕ → A} {J j w : ℕ → ℝ}
    (hp : 0 < p) (hL : 0 ≤ L) (hr : 0 ≤ ρ)
    (progress : ∀ d, 0 < d → d ≤ M.n → p ≤ M.s d (μ d))
    (cap : (M.n : ℝ) ≤ L*p) (hJ : M.Evaluates μ J) (hj : j 0 = 0)
    (chosen : ∀ d, 0 < d → d ≤ M.n → |residual M 1 M.cost j d (μ d)| ≤ ρ)
    (nonneg : ∀ d, d ≤ M.n → 0 ≤ w d)
    (total : ∑ d ∈ range (M.n + 1), w d = 1) :
    |M.mean w J - M.mean w j| ≤ L*ρ := by
  have hV : Exact M 1 M.cost μ J := by
    refine ⟨hJ.1, ?_⟩
    intro d hd hn
    have h := (M.costStep_iff hd hn (μ d) J).mpr (hJ.2 d hd hn)
    unfold residual expect tail
    linarith
  have bound := value_bound M zero_le_one le_rfl hp hL hr progress (Or.inl cap) hV hj chosen
  unfold Model.mean
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ d ∈ range (M.n + 1), |w d * J d - w d * j d| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ range (M.n + 1), w d * (L*ρ) := by
      apply sum_le_sum
      intro d hd
      have hn := Nat.lt_succ_iff.mp (mem_range.mp hd)
      rw [← mul_sub, abs_mul, abs_of_nonneg (nonneg d hn)]
      exact mul_le_mul_of_nonneg_left (bound d hn) (nonneg d hn)
    _ = L*ρ := by rw [← sum_mul,total,one_mul]

/-- A lower enclosure for each probability leaves at most the missing mass
times the payoff bound in either direction. The scalar term can include the
current trial value and the rounded generation cost. Use
b = n + γ ‖v‖∞ for the reward residual, or b = ‖j‖∞ for the cost residual. -/
theorem missing_mass {I : Type*} (s : Finset I) (P lo payoff : I → ℝ)
    {constant approx ε b : ℝ} (mass : ∑ i ∈ s, P i = 1)
    (lower : ∀ i ∈ s, lo i ≤ P i)
    (bound : ∀ i ∈ s, |payoff i| ≤ b)
    (cost : |constant - approx| ≤ ε) :
    |(constant + ∑ i ∈ s, P i * payoff i) - (approx + ∑ i ∈ s, lo i * payoff i)|
      ≤ ε + (1 - ∑ i ∈ s, lo i) * b := by
  rw [add_sub_add_comm, ← sum_sub_distrib]
  apply (abs_add_le _ _).trans
  apply add_le_add cost
  calc
    _ ≤ ∑ i ∈ s, |P i * payoff i - lo i * payoff i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, (P i - lo i) * b := by
      apply sum_le_sum
      intro i hi
      have h := sub_nonneg.mpr (lower i hi)
      rw [← sub_mul, abs_mul, abs_of_nonneg h]
      exact mul_le_mul_of_nonneg_left (bound i hi) h
    _ = (1 - ∑ i ∈ s, lo i) * b := by
      rw [← sum_mul, sum_sub_distrib, mass]

end OneMax.Certificate
