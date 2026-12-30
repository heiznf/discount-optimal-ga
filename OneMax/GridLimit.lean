import OneMax.Threshold
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# From the uniform approximation in (9) to the asymptotic threshold in (7)

The analytic input is given as explicit hypotheses. In particular, the
finite grids may vary with n and we never assume their maximizers converge.
Use b = s₁, x = m / √n, f = ψ(x), and k = B₀ / A₀ from the paper.
-/

noncomputable section
open Filter Topology

namespace OneMax.Threshold.Grid

variable {α : Type*}

/-- Compactness step of (9). An error tending to zero on every
sequence of interior scales tends uniformly to zero if both tails
obey a common bound. Only sufficiently large n are constrained. -/
theorem uniform_of_interior (A : ℕ → Finset α) (X E : ℕ → α → ℝ)
    {C : ℝ} (hc : 0 < C)
    (tails : ∀ᶠ n in atTop, ∀ i ∈ A n,
      0 < X n i ∧ |E n i| ≤ C * X n i ∧ |E n i| ≤ C / X n i)
    (interior : ∀ (N : ℕ → ℕ) (I : ℕ → α) (x : ℝ),
      Tendsto N atTop atTop → (∀ j, I j ∈ A (N j)) → 0 < x →
      Tendsto (fun j => X (N j) (I j)) atTop (𝓝 x) →
      Tendsto (fun j => E (N j) (I j)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i ∈ A n, |E n i| < ε := by
  intro ε hε
  by_contra bad
  obtain ⟨B, hB⟩ := eventually_atTop.1 tails
  have hp : ∀ j : ℕ, ∃ n, max B j ≤ n ∧ ∃ i ∈ A n, ε ≤ |E n i| := by
    intro j
    obtain ⟨n, hn, h⟩ := frequently_atTop.1 (not_eventually.mp bad) (max B j)
    push Not at h
    exact ⟨n, hn, h⟩
  choose N hN hI using hp
  choose I hmem hbad using hI
  have hNlim : Tendsto N atTop atTop :=
    tendsto_atTop_mono (fun j => (le_max_right B j).trans (hN j)) tendsto_id
  have hbnd (j : ℕ) : X (N j) (I j) ∈ Set.Icc (ε / C) (C / ε) := by
    obtain ⟨hx, hlo, hhi⟩ := hB _ ((le_max_left B j).trans (hN j)) _ (hmem j)
    constructor
    · rw [div_le_iff₀ hc, mul_comm]
      exact (hbad j).trans hlo
    · rw [le_div_iff₀ hε, mul_comm]
      exact (le_div_iff₀ hx).mp ((hbad j).trans hhi)
  obtain ⟨x, hx, φ, hφ, hφlim⟩ := isCompact_Icc.tendsto_subseq
    (x := fun j => X (N j) (I j)) hbnd
  have he := interior (N ∘ φ) (I ∘ φ) x (hNlim.comp hφ.tendsto_atTop)
    (fun j => hmem (φ j)) ((div_pos hε hc).trans_le hx.1) hφlim
  obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.mp he ε hε).exists
  rw [Real.dist_eq, sub_zero] at hj
  exact (hbad (φ j)).not_gt hj

/-- Taking a maximum does not amplify the uniform approximation error. -/
theorem max_transfer (G : Grid α) (f : α → ℝ) {t k ε : ℝ}
    (ht : 0 ≤ t) (hk : 0 ≤ k)
    (h : ∀ i ∈ G.A, |t * ratio G.b (G.s i) (G.c i) - k * f i| < ε) :
    |t * G.R - k * G.A.sup' G.nonempty f| < ε := by
  obtain ⟨i, hi, hi'⟩ := Finset.exists_mem_eq_sup' G.nonempty
    (fun j => ratio G.b (G.s j) (G.c j))
  obtain ⟨j, hj, hj'⟩ := Finset.exists_mem_eq_sup' G.nonempty f
  have h1 := mul_le_mul_of_nonneg_left (Finset.le_sup' f hi) hk
  have h2 := mul_le_mul_of_nonneg_left
    (Finset.le_sup' (fun r => ratio G.b (G.s r) (G.c r)) hj) ht
  rw [abs_sub_lt_iff]
  constructor
  · rw [R, hi']
    exact lt_of_le_of_lt (sub_le_sub_left h1 _) (abs_sub_lt_iff.mp (h i hi)).1
  · rw [hj']
    exact lt_of_le_of_lt (sub_le_sub_left h2 _) (abs_sub_lt_iff.mp (h j hj)).2

/-- The reciprocal step remains valid for a moving target bounded
away from zero. The target need not have a limit. -/
theorem reciprocal_transfer (u v : ℕ → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hl : ∀ᶠ n in atTop, δ ≤ v n)
    (he : Tendsto (fun n => u n - v n) atTop (𝓝 0)) :
    Tendsto (fun n => 1 / u n - 1 / v n) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h2 := half_pos hδ
  have heps := mul_pos hε (mul_pos h2 hδ)
  filter_upwards [hl, Metric.tendsto_nhds.mp he _ (lt_min h2 heps)] with n hn h
  rw [Real.dist_eq, sub_zero, lt_min_iff] at h
  have hx : δ / 2 < u n := by linarith only [hn, (abs_lt.mp h.1).1]
  have hu := h2.trans hx
  have hv := hδ.trans_le hn
  rw [Real.dist_eq, sub_zero, one_div, one_div, inv_sub_inv hu.ne' hv.ne',
    abs_div, abs_of_pos (mul_pos hu hv), abs_sub_comm, div_lt_iff₀ (mul_pos hu hv)]
  exact h.2.trans_le (mul_le_mul_of_nonneg_left
    (mul_le_mul hx.le hn hδ.le hu.le) hε.le)

/-- Extract a profitable competitor from a positive clipped maximum. -/
theorem gain_of_rate_pos (G : Grid α) (hr : 0 < G.R) : G.Gain := by
  obtain ⟨i, hi, hv⟩ := (G.beaten_iff zero_le_one le_rfl).mpr (by simpa using hr)
  have hi' := (comparison G.hb (G.hs i hi) zero_le_one le_rfl).mp hv
  exact ⟨i, hi, sub_pos.mp (by simpa using hi')⟩

/-- Equation (9) implies (7), written as convergence of the difference
to zero. The lower bound `cover` is only needed for one competitor at
each sufficiently large size. It also forces the gain condition of the
finite threshold theorem, hence the existence of a unique tie horizon. -/
theorem normalized_threshold (G : ℕ → Grid α) (f : ℕ → α → ℝ)
    {k δ : ℝ} (hk : 0 < k) (hδ : 0 < δ)
    (cover : ∀ᶠ n in atTop, ∃ i ∈ (G n).A, δ ≤ k * f n i)
    (uniform : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i ∈ (G n).A,
      |Real.sqrt n * ratio (G n).b ((G n).s i) ((G n).c i) - k * f n i| < ε) :
    (∀ᶠ n in atTop, (G n).Gain ∧
      (∃! H : ℝ, 1 ≤ H ∧ (G n).Tie (discount H))) ∧
    Tendsto (fun n => (1 / (G n).R) / Real.sqrt n -
      1 / (k * (G n).A.sup' (G n).nonempty (f n))) atTop (𝓝 0) := by
  let u (n : ℕ) : ℝ := Real.sqrt n * (G n).R
  let v (n : ℕ) : ℝ := k * (G n).A.sup' (G n).nonempty (f n)
  have hl : ∀ᶠ n in atTop, δ ≤ v n := by
    filter_upwards [cover] with n hn
    obtain ⟨i, hi, hb⟩ := hn
    exact hb.trans (mul_le_mul_of_nonneg_left (Finset.le_sup' (f n) hi) hk.le)
  have he : Tendsto (fun n => u n - v n) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [uniform ε hε] with n hn
    rw [Real.dist_eq, sub_zero]
    exact max_transfer (G n) (f n) (Real.sqrt_nonneg _) hk.le hn
  constructor
  · filter_upwards [hl, Metric.tendsto_nhds.mp he δ hδ] with n hn h
    rw [Real.dist_eq, sub_zero] at h
    have hu : 0 < u n := by linarith only [hn, (abs_lt.mp h).1]
    have hr : 0 < (G n).R := by
      apply lt_of_not_ge
      intro hn'
      exact hu.not_ge (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hn')
    have hg := (G n).gain_of_rate_pos hr
    exact ⟨hg, (G n).unique_tie_horizon hg⟩
  · have hint := reciprocal_transfer u v hδ hl he
    have hid (n : ℕ) : 1 / (G n).R / Real.sqrt n = 1 / u n := by
      rw [div_div, mul_comm]
    simp_rw [hid]
    exact hint

/-- The compactness argument, moving maximum and reciprocal combined.
Here E is exactly the signed error in (9). The tail estimates and
interior probability limits for the specific GA remain hypotheses. -/
theorem threshold_of_interior (G : ℕ → Grid α) (X f : ℕ → α → ℝ)
    {C k δ : ℝ} (hc : 0 < C) (hk : 0 < k) (hδ : 0 < δ)
    (cover : ∀ᶠ n in atTop, ∃ i ∈ (G n).A, δ ≤ k * f n i)
    (E : ℕ → α → ℝ)
    (err : E = fun (n : ℕ) (i : α) => Real.sqrt n * ratio (G n).b ((G n).s i) ((G n).c i) - k * f n i)
    (tails : ∀ᶠ n in atTop, ∀ i ∈ (G n).A,
      0 < X n i ∧ |E n i| ≤ C * X n i ∧ |E n i| ≤ C / X n i)
    (interior : ∀ (N : ℕ → ℕ) (I : ℕ → α) (x : ℝ),
      Tendsto N atTop atTop → (∀ j, I j ∈ (G (N j)).A) → 0 < x →
      Tendsto (fun j => X (N j) (I j)) atTop (𝓝 x) →
      Tendsto (fun j => E (N j) (I j)) atTop (𝓝 0)) :
    (∀ᶠ n in atTop, (G n).Gain ∧
      (∃! H : ℝ, 1 ≤ H ∧ (G n).Tie (discount H))) ∧
    Tendsto (fun n => (1 / (G n).R) / Real.sqrt n -
      1 / (k * (G n).A.sup' (G n).nonempty (f n))) atTop (𝓝 0) := by
  subst E
  exact normalized_threshold G f hk hδ cover
    (uniform_of_interior (fun n => (G n).A) X _ hc tails interior)

/-- The response profile in Theorem 3. -/
def psi (x : ℝ) : ℝ := (1 - Real.exp (-(x ^ 2))) / x

theorem psi_bounds {x : ℝ} (hx : 0 < x) :
    0 < psi x ∧ psi x ≤ x ∧ psi x ≤ 1 / x := by
  have ht := Real.add_one_le_exp (-(x ^ 2))
  unfold psi
  refine ⟨div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (neg_lt_zero.mpr (pow_pos hx 2)))) hx, ?_, ?_⟩
  · rw [div_le_iff₀ hx]
    linarith only [ht]
  · exact div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_pos _).le) hx.le

/-- Coverage in a fixed interval suffices even if the covered action
moves from one grid to the next. -/
theorem psi_cover {a b x : ℝ} (ha : 0 < a) (hl : a ≤ x) (hu : x ≤ b) :
    (1 - Real.exp (-(a ^ 2))) / b ≤ psi x := by
  have hx := ha.trans_le hl
  have hy := hx.trans_le hu
  have hnum : 0 ≤ 1 - Real.exp (-(a ^ 2)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
  have hcmp := Real.exp_le_exp.mpr (neg_le_neg (pow_le_pow_left₀ ha.le hl 2))
  rw [psi, div_le_div_iff₀ hy hx]
  rw [mul_comm _ x, mul_comm _ b]
  exact mul_le_mul hu (sub_le_sub_left hcmp 1) hnum hy.le

/-- From the union bound s ≤ 2x², c ≥ m = t x and c ≥ 2, estimate
the scaled clipped ratio in both tails. Here t = √n. -/
theorem ratio_tails (G : Grid α) {i : α} (hi : i ∈ G.A)
    {t x : ℝ} (ht : 0 ≤ t) (hx : 0 < x) (hb : G.b ≤ 1 / 2)
    (hc : t * x ≤ G.c i) (hs : G.s i ≤ 2 * x ^ 2) :
    0 ≤ t * ratio G.b (G.s i) (G.c i) ∧
    t * ratio G.b (G.s i) (G.c i) ≤ 8 * x ∧
    t * ratio G.b (G.s i) (G.c i) ≤ 4 / x := by
  let D := (1 - G.b) * (G.c i - 1)
  let L := max (G.s i - G.c i * G.b) 0
  have hd : 0 < D := mul_pos (sub_pos.mpr G.hb') (sub_pos.mpr (G.cost_gt hi))
  have hc' : 0 ≤ G.c i - 1 := sub_nonneg.mpr (G.cost_gt hi).le
  have h0 : 0 ≤ L := le_max_right _ _
  have hL : L ≤ G.s i := max_le
    (sub_le_self _ (mul_nonneg (zero_le_one.trans (G.cost_gt hi).le) G.hb.le)) (G.hs i hi).le
  have hD : t * x ≤ 4 * D := by
    have hm := mul_le_mul_of_nonneg_right hb hc'
    unfold D
    linarith only [hc, hm, G.hc i hi]
  have hbound : t * ratio G.b (G.s i) (G.c i) * x ≤ 4 * G.s i := by
    change t * (L / D) * x ≤ 4 * G.s i
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hd]
    calc
      t * L * x = t * x * L := by ring
      _ ≤ 4 * D * G.s i := mul_le_mul hD hL h0 (by linarith only [hd])
      _ = 4 * G.s i * D := by ring
  refine ⟨mul_nonneg ht (div_nonneg h0 hd.le), ?_, ?_⟩
  · apply le_of_mul_le_mul_right _ hx
    linarith only [hbound, hs]
  · rw [le_div_iff₀ hx]
    linarith only [hbound, G.hs' i hi]

theorem error_tails (G : Grid α) {i : α} (hi : i ∈ G.A)
    {t x k : ℝ} (ht : 0 ≤ t) (hx : 0 < x) (hb : G.b ≤ 1 / 2)
    (hc : t * x ≤ G.c i) (hs : G.s i ≤ 2 * x ^ 2) (hk : 0 < k) :
    |t * ratio G.b (G.s i) (G.c i) - k * psi x| ≤ (8 + k) * x ∧
    |t * ratio G.b (G.s i) (G.c i) - k * psi x| ≤ (8 + k) / x := by
  obtain ⟨hy, hy₁, hy₂⟩ := G.ratio_tails hi ht hx hb hc hs
  obtain ⟨hp, hp₁, hp₂⟩ := psi_bounds hx
  have hz := mul_nonneg hk.le hp.le
  have hz₁ := mul_le_mul_of_nonneg_left hp₁ hk.le
  have hz₂ := mul_le_mul_of_nonneg_left hp₂ hk.le
  have hkx := mul_pos hk hx
  constructor
  · rw [abs_le]
    constructor <;> linarith only [hy, hy₁, hz, hz₁, hx, hkx]
  · rw [abs_le, add_div]
    rw [← mul_div_assoc, mul_one] at hz₂
    have h8 : 4 / x ≤ 8 / x := div_le_div_of_nonneg_right (by norm_num) hx.le
    have h4 : 0 < 4 / x := div_pos (by norm_num) hx
    have hky := div_pos hk hx
    constructor <;> linarith only [hy, hy₂, hz, hz₂, h8, h4, hky]

/-- The scaled action x = m / √n. -/
def scale (n m : ℕ) : ℝ := (m : ℝ) / Real.sqrt n

/-- Signed difference appearing in (9) for the actual response profile. -/
def error (G : ℕ → Grid ℕ) (k : ℝ) (n m : ℕ) : ℝ :=
  Real.sqrt n * ratio (G n).b ((G n).s m) ((G n).c m) - k * psi (scale n m)

/-- Analytic part of Theorem 3, using the actual ψ and m / √n.
The remaining inputs concern one generation at distance one. The
hypothesis on s is implied by the union bound with q_m ≥ 1/2.
The constant k stands for B₀ / A₀. -/
theorem last_state_asymptotics (G : ℕ → Grid ℕ) {k a b : ℝ}
    (hk : 0 < k) (ha : 0 < a) (hab : a ≤ b)
    (cover : ∀ᶠ n in atTop, ∃ m ∈ (G n).A, a ≤ scale n m ∧ scale n m ≤ b)
    (bounds : ∀ᶠ n in atTop, (G n).b ≤ 1 / 2 ∧ ∀ m ∈ (G n).A,
      0 < m ∧ (m : ℝ) ≤ (G n).c m ∧ (G n).s m ≤ 2 * (scale n m) ^ 2)
    (interior : ∀ (N I : ℕ → ℕ) (x : ℝ),
      Tendsto N atTop atTop → (∀ j, I j ∈ (G (N j)).A) → 0 < x →
      Tendsto (fun j => scale (N j) (I j)) atTop (𝓝 x) →
      Tendsto (fun j => error G k (N j) (I j)) atTop (𝓝 0)) :
    (∀ᶠ n in atTop, (G n).Gain ∧
      (∃! H : ℝ, 1 ≤ H ∧ (G n).Tie (discount H))) ∧
    Tendsto (fun n => (1 / (G n).R) / Real.sqrt n -
      1 / (k * (G n).A.sup' (G n).nonempty (fun m => psi (scale n m)))) atTop (𝓝 0) := by
  let δ := k * ((1 - Real.exp (-(a ^ 2))) / b)
  have hδ : 0 < δ := mul_pos hk (div_pos
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (pow_pos ha 2)))) (ha.trans_le hab))
  have hcov : ∀ᶠ n in atTop, ∃ m ∈ (G n).A, δ ≤ k * psi (scale n m) := by
    filter_upwards [cover] with n hn
    obtain ⟨m, hm, hl, hu⟩ := hn
    exact ⟨m, hm, mul_le_mul_of_nonneg_left (psi_cover ha hl hu) hk.le⟩
  have hC : 0 < 8 + k := by linarith only [hk]
  refine threshold_of_interior G scale (fun n m => psi (scale n m)) hC hk hδ hcov
    (error G k) rfl ?_ interior
  filter_upwards [bounds, eventually_gt_atTop (0 : ℕ)] with n hn hn'
  intro m hm
  obtain ⟨hm', hc, hs⟩ := hn.2 m hm
  have ht : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn')
  have hx : 0 < scale n m := div_pos (Nat.cast_pos.mpr hm') ht
  have hc' : Real.sqrt n * scale n m ≤ (G n).c m := by
    rw [scale, mul_div_cancel₀ _ ht.ne']
    exact hc
  exact ⟨hx, (G n).error_tails hm ht.le hx hn.1 hc' hs hk⟩

/-- Rewriting the scaled ratio in a form regular at the interior limit. -/
private theorem scaled_ratio_eq (t b s c : ℝ) :
    t * ratio b s c = max (s - c * b) 0 /
      ((1 - b) * (c / t - 1 / t)) := by
  rw [← sub_div, ← mul_div_assoc, div_div_eq_mul_div, ratio, ← mul_div_assoc, mul_comm t]

/-- Interior step from the scalar success and cost limits in Section 5.2.
The clipping is harmless since the limiting numerator is positive. -/
theorem interior_error (G : ℕ → Grid ℕ) (N I : ℕ → ℕ)
    {A B x : ℝ} (ha : 0 < A) (hb : 0 < B) (hx : 0 < x)
    (hN : Tendsto N atTop atTop)
    (hX : Tendsto (fun j => scale (N j) (I j)) atTop (𝓝 x))
    (hs : Tendsto (fun j => (G (N j)).s (I j)) atTop
      (𝓝 (B * (1 - Real.exp (-(x ^ 2))))))
    (hc : Tendsto (fun j => (G (N j)).c (I j) / Real.sqrt (N j)) atTop (𝓝 (A * x)))
    (hb0 : Tendsto (fun j => (G (N j)).b) atTop (𝓝 0))
    (hcb : Tendsto (fun j => (G (N j)).c (I j) * (G (N j)).b) atTop (𝓝 0)) :
    Tendsto (fun j => error G (B / A) (N j) (I j)) atTop (𝓝 0) := by
  have ht : Tendsto (fun j => 1 / Real.sqrt (N j)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN))
  have ho : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hz : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have hnum := (hs.sub hcb).max hz
  have hden := (ho.sub hb0).mul (hc.sub ht)
  have hn : 0 < B * (1 - Real.exp (-(x ^ 2))) := mul_pos hb
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (pow_pos hx 2))))
  rw [sub_zero, max_eq_left hn.le] at hnum
  rw [sub_zero, sub_zero, one_mul] at hden
  have hv := hnum.div hden (mul_pos ha hx).ne'
  have hpsi := (ho.sub (hX.pow 2).neg.rexp).div hX hx.ne'
  have hk : Tendsto (fun _ : ℕ => B / A) atTop (𝓝 (B / A)) := tendsto_const_nhds
  have hdiff := hv.sub (hk.mul hpsi)
  have hid : B * (1 - Real.exp (-(x ^ 2))) / (A * x) =
      B / A * ((1 - Real.exp (-(x ^ 2))) / x) := (div_mul_div_comm _ _ _ _).symm
  rw [hid, sub_self] at hdiff
  simp only [error, scaled_ratio_eq, psi]
  exact hdiff

/-- Theorem 3 conditional on scalar one-generation estimates. These
are explicit premises, separate from the finite optimization argument.
Set A = 2 - exp(-1) and B = 1 - exp(-1/e) for the manuscript. -/
theorem threshold_of_scalar_limits (G : ℕ → Grid ℕ) {A B a b : ℝ}
    (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (hab : a ≤ b)
    (cover : ∀ᶠ n in atTop, ∃ m ∈ (G n).A, a ≤ scale n m ∧ scale n m ≤ b)
    (bounds : ∀ᶠ n in atTop, (G n).b ≤ 1 / 2 ∧ ∀ m ∈ (G n).A,
      0 < m ∧ (m : ℝ) ≤ (G n).c m ∧ (G n).s m ≤ 2 * (scale n m) ^ 2)
    (limits : ∀ (N I : ℕ → ℕ) (x : ℝ),
      Tendsto N atTop atTop → (∀ j, I j ∈ (G (N j)).A) → 0 < x →
      Tendsto (fun j => scale (N j) (I j)) atTop (𝓝 x) →
      Tendsto (fun j => (G (N j)).s (I j)) atTop
        (𝓝 (B * (1 - Real.exp (-(x ^ 2))))) ∧
      Tendsto (fun j => (G (N j)).c (I j) / Real.sqrt (N j)) atTop (𝓝 (A * x)) ∧
      Tendsto (fun j => (G (N j)).b) atTop (𝓝 0) ∧
      Tendsto (fun j => (G (N j)).c (I j) * (G (N j)).b) atTop (𝓝 0)) :
    (∀ᶠ n in atTop, (G n).Gain ∧
      (∃! H : ℝ, 1 ≤ H ∧ (G n).Tie (discount H))) ∧
    Tendsto (fun n => (1 / (G n).R) / Real.sqrt n -
      1 / (B / A * (G n).A.sup' (G n).nonempty (fun m => psi (scale n m)))) atTop (𝓝 0) := by
  apply last_state_asymptotics G (div_pos hB hA) ha hab cover bounds
  intro N I x hN hI hx hX
  obtain ⟨hs, hc, hb0, hcb⟩ := limits N I x hN hI hx hX
  exact interior_error G N I hA hB hx hN hX hs hc hb0 hcb

end OneMax.Threshold.Grid

