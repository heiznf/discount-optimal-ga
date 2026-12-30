import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Appendix A. A sufficient condition for strict Bellman optimality of action 1.
The state space includes the absorbing state, with zero reward and a self-loop.
We keep the one-generation hypotheses separate from the control argument.
All decimal constants below denote exact rational numbers.
-/

namespace OneMax.SmallAction

set_option autoImplicit false

/-- Conditional expectation with respect to a finite distribution. -/
structure Row (S : Type) [Fintype S] where
  p : S → ℝ
  nonneg : ∀ j, 0 ≤ p j
  total : ∑ j, p j = 1

variable {S : Type} [Fintype S]

def avg (P : Row S) (u : S → ℝ) : ℝ := ∑ j, P.p j * u j

theorem avg_const (P : Row S) (c : ℝ) : avg P (fun _ => c) = c := by
  simp only [avg, ← Finset.sum_mul, P.total, one_mul]

theorem avg_sub (P : Row S) (u v : S → ℝ) :
    avg P (fun j => u j - v j) = avg P u - avg P v := by
  simp only [avg, mul_sub, Finset.sum_sub_distrib]

theorem avg_scale (P : Row S) (c : ℝ) (u : S → ℝ) :
    avg P (fun j => c * u j) = c * avg P u := by
  unfold avg
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem avg_le (P : Row S) (u v : S → ℝ)
    (h : ∀ j, 0 < P.p j → u j ≤ v j) : avg P u ≤ avg P v := by
  apply Finset.sum_le_sum
  intro j _
  rcases (P.nonneg j).eq_or_lt with he | hl
  · simp [← he]
  · exact mul_le_mul_of_nonneg_left (h j hl) hl.le

/-- Eq. (A.1) using the rational upper bound 0.368 on exp(-1). -/
theorem gap_two {r g z q w : ℝ}
    (hz : z ≤ 1) (hq : 0 < q) (hq' : q ≤ 0.87) (hw : w ≤ 0.368)
    (hr : 0.56 * z - 1 ≤ r) (hg : g ≤ 2 * (2*z - z^2) / q) :
    0.12 < r - (g - 2 * (2 - 2*w) / q) := by
  have hg' := (le_div_iff₀ hq).mp hg
  have h1 := mul_le_mul_of_nonneg_right hr hq.le
  have h2 := mul_le_mul_of_nonneg_right hq' (show 0 ≤ 1.12 - 0.56*z by linarith)
  have h3 := div_mul_cancel₀ (2 * (2 - 2*w)) hq.ne'
  apply lt_of_mul_lt_mul_right _ hq.le
  linarith only [h1, h2, h3, hw, hg', sq_nonneg (z - 0.8782)]

theorem gap_large {r m g q w u : ℝ}
    (hm : 3 ≤ m) (hq : 0 < q) (hq' : q ≤ 1) (hw : w ≤ 0.368) (hu : u ≤ 0.136)
    (hr : -1 ≤ r) (hg : g ≤ m / q) :
    0.16*m < r - (g - m * (2 - w - u) / q) := by
  have hm0 : 0 ≤ m := by linarith
  have hg' := (le_div_iff₀ hq).mp hg
  have h1 := mul_le_mul_of_nonneg_right hr hq.le
  have h2 := mul_le_mul_of_nonneg_right hq' (show 0 ≤ 1 + 0.16*m by linarith)
  have h3 := div_mul_cancel₀ (m * (2 - w - u)) hq.ne'
  have h4 := mul_le_mul_of_nonneg_right hw hm0
  have h5 := mul_le_mul_of_nonneg_right hu hm0
  apply lt_of_mul_lt_mul_right _ hq.le
  linarith only [h1, h2, h3, h4, h5, hg', hm]


variable [DecidableEq S]

/-- New entry into the terminal state. This convention also covers its self-loop. -/
def hit (t i j : S) : ℝ := if i ≠ t ∧ j = t then 1 else 0

/-- Upper half of (A.2). The only positive jump permitted in the reward is
entry into the absorbing state. -/
theorem upper_jump (P : Row S) (r : S → ℝ) (t i : S)
    (jump : ∀ j, 0 < P.p j → r j - r i ≤ hit t i j) :
    avg P r - r i ≤ avg P (hit t i) ∧ avg P r - r i ≤ 1 := by
  have h := avg_le P (fun j => r j - r i) (hit t i) jump
  rw [avg_sub P r (fun _ => r i), avg_const] at h
  have hi : avg P (hit t i) ≤ avg P (fun _ => 1) := by
    apply avg_le
    intro j _
    unfold hit
    split <;> norm_num
  rw [avg_const] at hi
  exact ⟨h, h.trans hi⟩

/-- Lower half of (A.2) for action 1, and a two-sided residual bound.
The coefficient 3.2 bounds 2/q₁, and 1.6 bounds 1/q₁. -/
theorem reward_residual {n : ℝ} (hn : 0 < n) (P : Row S) (r d : S → ℝ) (t i : S)
    (jump : ∀ j, 0 < P.p j → r j - r i ≤ hit t i j)
    (lip : ∀ j, 0 < P.p j → -3.2 * (d i - d j) ≤ n * (r j - r i))
    (prog : avg P (fun j => d i - d j) ≤ 1.6)
    (prob : n * avg P (hit t i) ≤ 1.6) :
    |avg P r - r i| ≤ 5.12 / n := by
  have h := avg_le P (fun j => -3.2 * (d i - d j)) (fun j => n * (r j - r i)) lip
  rw [avg_scale P (-3.2) (fun j => d i - d j), avg_scale P n (fun j => r j - r i),
      avg_sub P r (fun _ => r i), avg_const] at h
  have h' := mul_le_mul_of_nonneg_left (upper_jump P r t i jump).1 hn.le
  apply (le_div_iff₀ hn).mpr
  rw [← abs_of_pos hn, ← abs_mul]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

omit [DecidableEq S] in
/-- A finite-space sup-norm contraction argument, with an arbitrary residual. -/
theorem contraction {γ b : ℝ} (P : S → Row S) (D : S → ℝ) (hγ : 0 ≤ γ)
    (hγ' : γ < 1)
    (recurrence : ∀ i, |D i - γ * avg (P i) D| ≤ b * (1 - γ)) :
    ∀ i, |D i| ≤ b := by
  intro i
  obtain ⟨k, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun j => |D j|)
    ⟨i, Finset.mem_univ _⟩
  have lo := avg_le (P k) (fun _ => -|D k|) D (fun j _ =>
    by linarith only [neg_le_abs (D j), hmax j (Finset.mem_univ _)])
  have hi := avg_le (P k) D (fun _ => |D k|) (fun j _ =>
    (le_abs_self _).trans (hmax j (Finset.mem_univ _)))
  rw [avg_const] at lo hi
  have t1 := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨lo, hi⟩) hγ
  rw [← abs_of_nonneg hγ, ← abs_mul, abs_of_nonneg hγ] at t1
  have t2 := abs_sub_le (D k) (γ * avg (P k) D) 0
  simp only [sub_zero] at t2
  apply (hmax i (Finset.mem_univ _)).trans
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hγ')
  linarith only [t1, t2, recurrence k]

omit [DecidableEq S] in
/-- A normalized form of ‖W − F‖∞ ≤ 5.12 / (n η²), specialized to n η² ≥ 100.
We work with D = ηW − r₁, avoiding division by η in the Bellman inequalities. -/
theorem value_error {n γ : ℝ} (hn : 0 < n) (hγ : 0 ≤ γ) (hγ' : γ < 1)
    (scale : 100 ≤ n * (1-γ)^2)
    (P : S → Row S) (r W : S → ℝ)
    (fixed : ∀ i, W i = r i + γ * avg (P i) W)
    (resid : ∀ i, |avg (P i) r - r i| ≤ 5.12 / n) :
    ∀ i, |(1-γ) * W i - r i| ≤ 0.0512 * (1-γ) := by
  apply contraction P (fun i => (1-γ)*W i - r i) hγ hγ'
  intro i
  rw [avg_sub (P i) (fun j => (1-γ)*W j) r, avg_scale (P i) (1-γ) W]
  have hid :
      (1-γ)*W i - r i - γ*((1-γ)*avg (P i) W - avg (P i) r) =
      γ * (avg (P i) r - r i) := by rw [fixed i]; ring
  rw [hid, abs_mul, abs_of_nonneg hγ]
  have h1 : γ * |avg (P i) r - r i| ≤ |avg (P i) r - r i| :=
    mul_le_of_le_one_left (abs_nonneg _) hγ'.le
  apply h1.trans ((resid i).trans _)
  apply (div_le_iff₀ hn).mpr
  linarith only [scale]

/-- Numerical step at the end of Appendix A. The available margin is strictly
positive, including the boundary n η² = 100. -/
theorem continuation_margin {n γ m x δ : ℝ}
    (hγ : 0 ≤ γ) (hγ' : γ < 1) (scale : 100 ≤ n * (1-γ)^2)
    (hitBound : n * x ≤ 1.2 * m^2) (one : x ≤ 1)
    (gap : (m = 2 ∧ 0.12 < δ) ∨ (3 ≤ m ∧ 0.16*m < δ)) :
    γ*x + 0.1024*(1-γ) < (1-γ)*δ := by
  have he : 0 < 1-γ := sub_pos.mpr hγ'
  have delta : 0.12 < δ := by rcases gap with h|h <;> linarith
  have hd := mul_lt_mul_of_pos_left delta he
  by_cases hx : x ≤ 0
  · have := mul_nonpos_of_nonneg_of_nonpos hγ hx
    linarith
  have xp : 0 < x := lt_of_not_ge hx
  have hscaled : 100*x ≤ 1.2*m^2*(1-γ)^2 := by
    have h1 := mul_le_mul_of_nonneg_right scale xp.le
    have h2 := mul_le_mul_of_nonneg_right hitBound (sq_nonneg (1-γ))
    linarith only [h1,h2]
  rcases gap with ⟨hm, _⟩|⟨hm, hgap⟩
  · subst m
    have h1 := mul_le_mul_of_nonneg_left hscaled hγ
    have h2 := mul_nonneg (sq_nonneg (γ - 0.5)) he.le
    linarith only [h1, h2, hd, he]
  · have hm0 : 0 < m := by linarith
    have hh : x ≤ 0.11*m*(1-γ) := by
      have h1 := mul_le_mul_of_nonneg_right one xp.le
      have h2 := mul_nonneg (sq_nonneg m) (sq_nonneg (1-γ))
      apply le_of_sq_le_sq _ (by positivity)
      linarith only [h1,h2,hscaled]
    have h3 := mul_le_of_le_one_left xp.le hγ'.le
    have h4 := mul_le_mul_of_nonneg_left hm he.le
    have h5 := mul_lt_mul_of_pos_left hgap he
    linarith only [hh,h3,h4,h5,he]

/-- The term γ Eₘ D − D(d) from (A.3) is bounded above by twice the
uniform error. Here q is the reward for the proposed alternative. -/
theorem strict_deviation {n γ m q : ℝ} (hn : 0 < n)
    (hγ : 0 ≤ γ) (hγ' : γ < 1) (scale : 100 ≤ n * (1-γ)^2)
    (r W : S → ℝ) (err : ∀ j, |(1-γ)*W j - r j| ≤ 0.0512*(1-γ))
    (P : Row S) (t i : S)
    (jump : ∀ j, 0 < P.p j → r j - r i ≤ hit t i j)
    (prob : n * avg P (hit t i) ≤ 1.2 * m^2)
    (gap : (m = 2 ∧ 0.12 < r i - q) ∨ (3 ≤ m ∧ 0.16*m < r i - q)) :
    q + γ * avg P W < W i := by
  have he : 0 < 1-γ := sub_pos.mpr hγ'
  have hu := upper_jump P r t i jump
  have hb := (mul_le_mul_of_nonneg_left hu.1 hn.le).trans prob
  have hc := continuation_margin hγ hγ' scale hb hu.2 gap
  have ha := avg_le P (fun j => (1-γ)*W j - r j) (fun _ => 0.0512*(1-γ))
    (fun j _ => (abs_le.mp (err j)).2)
  rw [avg_sub P (fun j => (1-γ)*W j) r, avg_scale P (1-γ) W, avg_const] at ha
  have h1 := mul_le_mul_of_nonneg_left ha hγ
  have h2 := (abs_le.mp (err i)).1
  have h3 := mul_le_of_le_one_left (show 0 ≤ 0.0512*(1-γ) by positivity) hγ'.le
  apply lt_of_mul_lt_mul_left _ he.le
  linarith only [hc,h1,h2,h3]

/-- Local model data for one alternative m. The m=2 branch uses the paired
mutation estimate. Here w = ω₁, u = ω_{m-1} and z = d/n. -/
def alternative (m r q : ℝ) : Prop :=
  ∃ g Q w : ℝ, 0 < Q ∧ w ≤ 0.368 ∧
    ((m = 2 ∧ q = g - 2*(2-2*w)/Q ∧ Q ≤ 0.87 ∧
      ∃ z : ℝ, z ≤ 1 ∧ 0.56*z-1 ≤ r ∧ g ≤ 2*(2*z-z^2)/Q) ∨
     (3 ≤ m ∧ Q ≤ 1 ∧ -1 ≤ r ∧ g ≤ m/Q ∧
      ∃ u : ℝ, u ≤ 0.136 ∧ q = g - m*(2-w-u)/Q))

theorem gap_of_data {m r q : ℝ} (h : alternative m r q) :
    (m = 2 ∧ 0.12 < r - q) ∨ (3 ≤ m ∧ 0.16*m < r - q) := by
  obtain ⟨g,Q,w,hQ,hw, h|h⟩ := h
  · obtain ⟨hm,eq,hQ',z,hz,hr,hg⟩ := h
    rw [eq]
    exact Or.inl ⟨hm, gap_two hz hQ hQ' hw hr hg⟩
  · obtain ⟨hm,hQ',hr,hg,u,hu,eq⟩ := h
    rw [eq]
    exact Or.inr ⟨hm, gap_large hm hQ hQ' hw hu hr hg⟩

variable {A : Type}

/-- The model-specific inputs. We do not infer these from a sampler.
There is no assumption of optimality, no Bellman gap assumption and no
assumption on the quality of the value-function approximation. -/
structure Inputs (n : ℝ) (P : A → S → Row S) (r : A → S → ℝ)
    (d : S → ℝ) (t : S) (base : A) : Prop where
  terminal : ∀ a, r a t = 0
  absorbing : ∀ a j, 0 < (P a t).p j → j = t
  jump : ∀ a i j, 0 < (P a i).p j → r base j - r base i ≤ hit t i j
  coupling : ∀ i j, 0 < (P base i).p j →
      -3.2 * (d i - d j) ≤ n * (r base j - r base i)
  progress : ∀ i, avg (P base i) (fun j => d i - d j) ≤ 1.6
  prob : ∀ i, n * avg (P base i) (hit t i) ≤ 1.6
  others : ∀ a i, a ≠ base → i ≠ t →
    ∃ m : ℝ, alternative m (r base i) (r a i) ∧
      n * avg (P a i) (hit t i) ≤ 1.2 * m^2

/-- Conditional form of Theorem 2. Every alternative is strictly worse at
every nonterminal state. Agent-independent action labels allow a restricted
grid of any size. -/
theorem strict_optimality {n γ : ℝ} {P : A → S → Row S} {r : A → S → ℝ}
    {d : S → ℝ} {t : S} {base : A}
    (model : Inputs n P r d t base)
    (hγ : 0 ≤ γ) (hγ' : γ < 1) (scale : 100 ≤ n * (1-γ)^2)
    (W : S → ℝ) (fixed : ∀ i, W i = r base i + γ * avg (P base i) W) :
    ∀ a i, a ≠ base → i ≠ t → r a i + γ * avg (P a i) W < W i := by
  have hn : 0 < n := by
    by_contra! h
    have hh := mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg (1-γ))
    linarith
  have hr := fun i => reward_residual hn (P base i) (r base) d t i
    (model.jump base i) (model.coupling i) (model.progress i) (model.prob i)
  have he := value_error hn hγ hγ' scale (P base) (r base) W fixed hr
  intro a i ha hi
  obtain ⟨m,hd,hp⟩ := model.others a i ha hi
  exact strict_deviation hn hγ hγ' scale (r base) W he (P a i) t i
    (model.jump a i) hp (gap_of_data hd)

omit [DecidableEq S] in
/-- Comparison principle for a row-wise Bellman subsolution and supersolution.
In particular it applies when V solves the fixed-policy equations. -/
theorem comparison {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ < 1)
    (P : S → Row S) (r V W : S → ℝ)
    (lo : ∀ i, V i ≤ r i + γ * avg (P i) V)
    (hi : ∀ i, r i + γ * avg (P i) W ≤ W i) : ∀ i, V i ≤ W i := by
  intro i
  obtain ⟨k, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun j => V j - W j)
    ⟨i, Finset.mem_univ _⟩
  have hav := avg_le (P k) (fun j => V j - W j) (fun _ => V k - W k)
    (fun j _ => hmax j (Finset.mem_univ _))
  rw [avg_sub, avg_const] at hav
  have hd := mul_le_mul_of_nonneg_left hav hγ
  have hs : V k ≤ W k := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hγ')
    linarith only [lo k, hi k, hd]
  linarith only [hmax i (Finset.mem_univ _), hs]

/-- Any deterministic policy satisfying its evaluation equations is weakly
dominated at every state, strictly so wherever it departs from action 1
before absorption. This comparison also covers an optimal selector when one
is supplied with its Bellman equations. -/
theorem policy_comparison {n γ : ℝ} {P : A → S → Row S} {r : A → S → ℝ}
    {d : S → ℝ} {t : S} {base : A}
    (model : Inputs n P r d t base)
    (hγ : 0 ≤ γ) (hγ' : γ < 1) (scale : 100 ≤ n * (1-γ)^2)
    (W : S → ℝ) (fixed : ∀ i, W i = r base i + γ * avg (P base i) W)
    (π : S → A) (V : S → ℝ) (eval : ∀ i, V i = r (π i) i + γ * avg (P (π i) i) V) :
    (∀ i, V i ≤ W i) ∧ (∀ i, π i ≠ base → i ≠ t → V i < W i) := by
  have strict := strict_optimality model hγ hγ' scale W fixed
  have terminal : ∀ a, avg (P a t) W = W t := by
    intro a
    have h : avg (P a t) W = avg (P a t) (fun _ => W t) := by
      apply le_antisymm <;> apply avg_le <;> intro j hj <;> rw [model.absorbing a j hj]
    rw [h, avg_const]
  have hi : ∀ i, r (π i) i + γ * avg (P (π i) i) W ≤ W i := by
    intro i
    by_cases ht : i = t
    · subst i
      have h := fixed t
      rw [model.terminal, terminal] at h ⊢
      exact h.symm.le
    by_cases ha : π i = base
    · rw [ha]
      exact (fixed i).symm.le
    exact (strict _ _ ha ht).le
  have dom := comparison hγ hγ' (fun i => P (π i) i) (fun i => r (π i) i) V W
    (fun i => (eval i).le) hi
  refine ⟨dom, ?_⟩
  intro i ha ht
  have h := avg_le (P (π i) i) V W (fun j _ => dom j)
  have hh := mul_le_mul_of_nonneg_left h hγ
  linarith only [eval i, hh, strict (π i) i ha ht]

end OneMax.SmallAction
