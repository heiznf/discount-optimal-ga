import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! Analytical estimates for Sections 6.4 and 6.5.
The finite sums over distance blocks can use expected occupancy weights.
The stochastic hypotheses are explicit in the statements below. -/

namespace OneMax.Drift

open Finset Real

/-- Equation (18), with the available upper bound on the potential drop. -/
theorem log_remainder {v L : ℝ} (hv : 0 ≤ v) (hv' : v < 1)
    (hL : -log (1 - v) ≤ L) :
    0 ≤ -log (1 - v) - v ∧ -log (1 - v) - v ≤ (2 + 4 * L) * v ^ 2 := by
  have hp : 0 < 1 - v := by linarith
  have hlow := log_le_sub_one_of_pos hp
  have hL0 : 0 ≤ L := by linarith
  refine ⟨by linarith, ?_⟩
  by_cases h : v ≤ 1 / 2
  · have hi := log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [log_inv] at hi
    have hinv : (1 - v)⁻¹ ≤ 1 + v + 2 * v ^ 2 := by
      rw [← one_div, div_le_iff₀ hp]
      nlinarith [mul_nonneg (sq_nonneg v) (show 0 ≤ 1 - 2*v by linarith)]
    nlinarith [mul_nonneg hL0 (sq_nonneg v)]
  · have hsq : 0 ≤ 4 * v ^ 2 - 1 := by nlinarith
    nlinarith [mul_nonneg hL0 hsq, sq_nonneg v]

/-- The change of variables in (18) also covers a jump to distance zero. -/
theorem potential_drop {d D g : ℝ} (hD : 0 < D) (hg : 0 ≤ g) (hgd : g ≤ d) :
    let L := log (1 + d / D)
    let v := g / (d + D)
    let drop := L - log (1 + (d - g) / D)
    0 ≤ drop - v ∧ drop - v ≤ (2 + 4 * L) * v ^ 2 := by
  have hd : 0 ≤ d := hg.trans hgd
  have ha : 0 < d + D := by positivity
  have hb := div_nonneg (sub_nonneg.mpr hgd) hD.le
  have hv : g / (d + D) < 1 := by rw [div_lt_iff₀ ha]; linarith
  have hEq : -log (1 - g / (d + D)) =
      log (1 + d / D) - log (1 + (d - g) / D) := by
    rw [show 1 - g / (d + D) = (1 + (d - g) / D) / (1 + d / D) by
          field_simp; ring, log_div (by linarith : 1 + (d-g)/D ≠ 0) (by positivity)]
    ring
  have hu : -log (1 - g / (d + D)) ≤ log (1 + d / D) := by
    rw [hEq]
    exact sub_le_self _ (log_nonneg (by linarith))
  have h := log_remainder (div_nonneg hg ha.le) hv hu
  rw [hEq] at h
  exact h

/-- The radii are indexed from zero, so the first radius is 2 D. -/
structure Blocks (n D H : ℝ) (r : ℕ → ℝ) (N : ℕ) : Prop where
  npos : 0 < n
  Dge : 1 ≤ D
  Hge : 0 ≤ H
  cutoff : H ^ 2 ≤ n * D
  first : r 0 = 2 * D
  twice : ∀ i, r (i + 1) = 2 * r i
  last : r N ≤ 4 * n

variable {n D H : ℝ} {r : ℕ → ℝ} {N : ℕ}

theorem Blocks.pos (h : Blocks n D H r N) (i : ℕ) : 0 < r i := by
  induction i with
  | zero => rw [h.first]; linarith [h.Dge]
  | succ i ih => rw [h.twice]; exact mul_pos (by norm_num) ih

/-- A finite-difference comparison for all the dyadic sums. -/
private theorem compare_sum (f g : ℕ → ℝ) (M : ℕ)
    (h : ∀ i, f i ≤ g (i+1) - g i) :
    (∑ i ∈ range M, f i) ≤ g M - g 0 := by
  induction M with
  | zero => simp
  | succ i ih => rw [sum_range_succ]; linarith [h i]

/-- Equation (17), including an explicit absolute constant for its RHS. -/
theorem dyadic_expenditure (h : Blocks n D H r N) :
    (∑ i ∈ range N, √2 * (r i + H) / √(n * r i)) ≤ 20 := by
  have hn := h.npos
  have hH := h.Hge
  have hs : (4:ℝ)/3 ≤ √2 := by
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), sqrt_nonneg (2:ℝ)]
  have hs2 : √2 ≤ (2:ℝ) := sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  let a (i : ℕ) := √(r i / n)
  let b (i : ℕ) := H / √(n * r i)
  have ag (i : ℕ) : 0 ≤ a i := sqrt_nonneg _
  have bg (i : ℕ) : 0 ≤ b i := div_nonneg hH (sqrt_nonneg _)
  have an (i : ℕ) : a (i+1) = √2 * a i := by
    unfold a
    rw [h.twice, mul_div_assoc, sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  have bn (i : ℕ) : √2 * b (i+1) = b i := by
    unfold b
    rw [h.twice, mul_left_comm n, sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    have hr := h.pos i
    field_simp
  have ah : a N ≤ 2 :=
    sqrt_le_iff.mpr ⟨by norm_num, (div_le_iff₀ hn).mpr (by linarith [h.last])⟩
  have bh : b 0 ≤ 1 := by
    have hr := h.pos 0
    apply (div_le_iff₀ (sqrt_pos.mpr (mul_pos hn hr))).mpr
    rw [one_mul]
    have ht : H ^ 2 ≤ n * r 0 := by
      rw [h.first]
      nlinarith [h.cutoff, sq_nonneg H]
    nlinarith [sq_sqrt (mul_pos hn hr).le, sqrt_nonneg (n * r 0)]
  apply le_trans (compare_sum _ (fun i => 6 * a i - 8 * b i) N ?_)
  · linarith [ag 0, bg N]
  intro i
  have hr := h.pos i
  have he : r i / √(n * r i) = a i := by
    unfold a
    rw [sqrt_mul hn.le, sqrt_div hr.le]
    field_simp
    nlinarith [sq_sqrt hr.le]
  have hy : √2 * (r i + H) / √(n * r i) = √2 * (a i + b i) := by
    rw [mul_div_assoc, add_div, he]
  have hai : 4 / (3:ℝ) * a i ≤ a (i+1) := by
    rw [an]; exact mul_le_mul_of_nonneg_right hs (ag i)
  have hbi : 4 / (3:ℝ) * b (i+1) ≤ b i :=
    (mul_le_mul_of_nonneg_right hs (bg (i+1))).trans_eq (bn i)
  rw [hy]
  linarith [mul_le_mul_of_nonneg_right hs2 (add_nonneg (ag i) (bg i))]

/-- The ordinary terms in (19) after bounding the logarithm in block i
    by i + 2 and charging a uniform multiple of n visits to the block. -/
noncomputable def base (n D R : ℝ) (i : ℕ) : ℝ := R / n + D / R + ((i : ℝ) + 3) / R

theorem dyadic_ordinary (h : Blocks n D H r N) :
    (∑ i ∈ range N, base n D (r i) i) ≤ 9 := by
  have hn := h.npos
  have hD : 0 < D := by linarith [h.Dge]
  let F (i : ℕ) := r i / n - (2 * D + 2 * (i : ℝ) + 8) / r i
  have h0 : -5 ≤ F 0 := by
    unfold F
    rw [h.first, Nat.cast_zero]
    have ht : (2 * D + 2 * 0 + 8) / (2 * D) ≤ 5 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith [h.Dge])
    linarith [div_nonneg (by positivity : 0 ≤ 2 * D) hn.le]
  have hN : F N ≤ 4 := by
    have hr := h.pos N
    exact le_trans (sub_le_self _ (by positivity))
      ((div_le_iff₀ hn).mpr (by linarith [h.last]))
  refine (compare_sum _ F N ?_).trans (by linarith)
  intro i
  have hr := h.pos i
  unfold F base
  rw [h.twice, Nat.cast_add, Nat.cast_one]
  apply le_of_eq
  field_simp
  ring

/-- Sum the drift error block by block. Here t is the expected number
    of visits, x the expected extra cost, and E the expected total potential
    drop in that block. The assumption localErr is (19) integrated over
    one block, before imposing visit or expenditure bounds. -/
theorem total_error (h : Blocks n D H r N) {A B κ : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    {t x E : ℕ → ℝ}
    (visits : ∀ i ∈ range N, t i ≤ A * n)
    (budget : ∀ i ∈ range N, x i ≤ r i + H)
    (localErr : ∀ i ∈ range N, |E i - κ / n * t i| ≤
      B * (2 * base n D (r i) i * (t i / n) + √2 * x i / √(n * r i))) :
    |(∑ i ∈ range N, E i) - κ / n * (∑ i ∈ range N, t i)| ≤
    B * (2 * 9 * A + 20) := by
  have hn := h.npos
  have hD : 0 < D := by linarith [h.Dge]
  rw [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  let G (i : ℕ) := B * (2 * base n D (r i) i * A + √2 * (r i + H) / √(n * r i))
  refine le_trans (b := ∑ i ∈ range N, G i) (sum_le_sum ?_) ?_
  · intro i hi
    have hr := h.pos i
    have hbase : 0 ≤ 2 * base n D (r i) i := by unfold base; positivity
    apply (localErr i hi).trans
    apply mul_le_mul_of_nonneg_left _ hb
    exact add_le_add (mul_le_mul_of_nonneg_left ((div_le_iff₀ hn).mpr (visits i hi)) hbase)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (budget i hi) (sqrt_nonneg _))
        (sqrt_nonneg _))
  · unfold G
    rw [← mul_sum, sum_add_distrib, ← sum_mul, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (dyadic_ordinary h)
        (by norm_num : (0:ℝ) ≤ 2)) ha) (dyadic_expenditure h)) hb

/-- Equation (3) for the short/intermediate horizon regime from the
    expected block budgets, the local drift estimate, telescoping, and (16).
    The error constant is independent of n, d, D, H and the number of blocks. -/
theorem uniform_expansion (h : Blocks n D H r N)
    {A B C κ J d Lend : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hk : 0 < κ)
    {t x E : ℕ → ℝ}
    (visits : ∀ i ∈ range N, t i ≤ A * n)
    (budget : ∀ i ∈ range N, x i ≤ r i + H)
    (localErr : ∀ i ∈ range N, |E i - κ / n * t i| ≤
      B * (2 * base n D (r i) i * (t i / n) + √2 * x i / √(n * r i)))
    (tel : ∑ i ∈ range N, E i = log (1 + d / D) - Lend)
    (terminal : |Lend| ≤ log 2)
    (cost : |J - ∑ i ∈ range N, t i| ≤ C * n) :
    |J - κ⁻¹ * n * log (1 + d / D)| ≤
      (C + κ⁻¹ * (B * (2 * 9 * A + 20) + log 2)) * n := by
  have hn := h.npos
  have ht := total_error h ha hb visits budget localErr
  rw [tel] at ht
  let L := log (1 + d / D)
  let T := ∑ i ∈ range N, t i
  have he : J - κ⁻¹ * n * L =
      (J - T) - κ⁻¹ * n * ((L - Lend - κ / n * T) + Lend) := by
    field_simp; ring
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_of_pos (by positivity : 0 < κ⁻¹ * n)]
  refine (add_le_add cost (mul_le_mul_of_nonneg_left
    ((abs_add_le _ _).trans (add_le_add ht terminal)) (by positivity : 0 ≤ κ⁻¹ * n))).trans ?_
  apply le_of_eq
  ring

private theorem total_div {ι : Type*} (s : Finset ι) (p : ι → ℝ) (y : ℝ) :
    (∑ i ∈ s, p i) / y = ∑ i ∈ s, p i / y := by
  simp only [div_eq_mul_inv, sum_mul]

/-- Integrate the first inequality of (19) under any finite row of
    nonnegative transition weights. No independence is required. -/
theorem expected_log_error {ι : Type*} (s : Finset ι) (p g : ι → ℝ)
    {d κ : ℝ} (hD : 0 < D)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hg : ∀ i ∈ s, 0 ≤ g i ∧ g i ≤ d) :
    |(∑ i ∈ s, p i * (log (1+d/D) - log (1+(d-g i)/D))) - κ/n| ≤
    |(∑ i ∈ s, p i * g i)/(d+D) - κ/n| +
    (2+4*log (1+d/D)) * (∑ i ∈ s, p i * (g i)^2) / (d+D)^2 := by
  let drop (i : ι) := log (1+d/D) - log (1+(d-g i)/D)
  let err (i : ι) := p i * (drop i - g i / (d+D))
  have hlocal (i : ι) (hi : i ∈ s) :
      |err i| ≤ (2+4*log (1+d/D)) * (p i * (g i)^2) / (d+D)^2 := by
    obtain ⟨hl,hu⟩ := potential_drop hD (hg i hi).1 (hg i hi).2
    rw [abs_of_nonneg (show 0 ≤ err i from mul_nonneg (hp i hi) hl)]
    refine (mul_le_mul_of_nonneg_left hu (hp i hi)).trans ?_
    apply le_of_eq
    rw [div_pow]
    ring
  have hb := (abs_sum_le_sum_abs err s).trans (sum_le_sum hlocal)
  rw [← total_div, ← mul_sum] at hb
  have he : (∑ i ∈ s, p i * drop i) - κ/n =
      ((∑ i ∈ s, p i * g i)/(d+D) - κ/n) + ∑ i ∈ s, err i := by
    unfold err
    simp only [mul_sub, ← mul_div_assoc, sum_sub_distrib, ← total_div]
    ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add le_rfl hb)

/-- Second inequality of (19) with an explicit constant. The parameter
    K controls the scaled extra cost, while a bounds both moment errors. -/
theorem moment_bound {d a K b κ μ m L : ℝ}
    (hn : 0 < n) (hD : 0 < D) (hd : 0 < d)
    (ha : 0 ≤ a) (hK : 0 ≤ K) (hb : 0 ≤ b) (hk : 0 ≤ κ) (hl : 0 ≤ L)
    (size : (1+L) * b ≤ K*d)
    (first : |μ - κ * (d/n)| ≤ a * ((d/n)^2 + b))
    (second : m ≤ a * (d/n + b^2)) :
    |μ/(d+D) - κ/n| + (2+4*L)*m / (d+D)^2 ≤
      (a*(5+4*K)+κ) * (1/n * (d/n + D/d + (1+L)/d) + b/d) := by
  have ht : 0 < d+D := by positivity
  have h1 : |μ/(d+D) - κ/n| ≤ (a*((d/n)^2 + b) + κ * (D/n))/d := by
    rw [show μ/(d+D) - κ/n = ((μ - κ * (d/n)) - κ * (D/n))/(d+D) by
      field_simp; ring, abs_div, abs_of_pos ht]
    have hi := abs_sub (μ - κ * (d/n)) (κ * (D/n))
    rw [abs_of_nonneg (by positivity : 0 ≤ κ * (D/n))] at hi
    exact div_le_div₀ (by positivity) (hi.trans (add_le_add first le_rfl)) hd (by linarith)
  have h2 : (2+4*L)*m / (d+D)^2 ≤
      4*a*((1+L)*(d/n) + K*d*b)/d^2 := by
    have iu : (2+4*L)*m ≤ 4*a*((1+L)*(d/n) + K*d*b) := by
      apply (mul_le_mul_of_nonneg_left second (by positivity : 0 ≤ 2+4*L)).trans
      have t : (2+4*L) ≤ 4*(1+L) := by linarith
      apply (mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ a*(d/n+b^2))).trans
      nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right size hb) ha]
    exact div_le_div₀ (by positivity) iu (by positivity) (by nlinarith)
  apply (add_le_add h1 h2).trans
  have he :
      (a*((d/n)^2 + b) + κ * (D/n))/d + 4*a*((1+L)*(d/n) + K*d*b)/d^2 =
      a*(1/n*(d/n)) + κ*(1/n*(D/d)) + 4*a*(1/n*((1+L)/d)) + (a+4*a*K)*(b/d) := by
    field_simp; ring
  rw [he, mul_add (1/n) _ _, mul_add (1/n) _ _, mul_add (a*(5+4*K)+κ),
    mul_add (a*(5+4*K)+κ), mul_add (a*(5+4*K)+κ)]
  apply add_le_add
  · apply add_le_add
    · apply add_le_add
      · exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      · exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    · exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  · exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

/-- Absorb the quadratic correction, using the horizon cutoff H² ≤ n D
    and the individual expected extra expenditure e ≤ 14 H. -/
theorem absorb {d e : ℝ} (hn : 0 < n) (hD : 0 < D) (hdD : D ≤ d)
    (hcut : H^2 ≤ n * D) (he : 0 ≤ e) (heH : e ≤ 14*H) :
    (1 + log (1 + d/D)) * (e * √(d/n)) ≤ 42 * d := by
  have hd : 0 < d := hD.trans_le hdD
  let t := √(d/D)
  have ht : 0 ≤ t := sqrt_nonneg _
  have ht2 : t^2 = d/D := sq_sqrt (by positivity)
  have ht1 : 1 ≤ t := by nlinarith [(one_le_div hD).mpr hdD]
  have hi : log (1 + d/D) ≤ 2*t := by
    have hlt : 1+d/D ≤ (1+t)^2 := by nlinarith
    have hu := Real.log_le_log (by positivity) hlt
    rw [Real.log_pow, Nat.cast_ofNat] at hu
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1+t)]
  have hv : (t * (H * √(d/n)))^2 ≤ d^2 := by
    rw [mul_pow, ht2, mul_pow, sq_sqrt (by positivity : 0 ≤ d/n)]
    calc
      _ ≤ d/D * ((n*D) * (d/n)) := by gcongr
      _ = _ := by field_simp
  have hv' : t * (H * √(d/n)) ≤ d := by nlinarith
  calc
    _ ≤ (3*t) * (e * √(d/n)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ (3*t) * (14*H * √(d/n)) := by gcongr
    _ ≤ 42*d := by linarith

/-- Combine (18) and the first two moment estimates to obtain (19) for
    a finite transition row. Here e is the expected extra cost c_m - 1. -/
theorem one_step {ι : Type*} (s : Finset ι) (p g : ι → ℝ)
    {a d e κ : ℝ} (hn : 0 < n) (hD : 0 < D) (hdD : D ≤ d)
    (ha : 0 ≤ a) (hk : 0 ≤ κ) (hcut : H^2 ≤ n * D)
    (he : 0 ≤ e) (heH : e ≤ 14*H) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hg : ∀ i ∈ s, 0 ≤ g i ∧ g i ≤ d)
    (first : |(∑ i ∈ s, p i * g i) - κ*(d/n)| ≤ a*((d/n)^2 + e*√(d/n)))
    (second : (∑ i ∈ s, p i * (g i)^2) ≤ a*(d/n + (e*√(d/n))^2)) :
    |(∑ i ∈ s, p i * (log (1+d/D) - log (1+(d-g i)/D))) - κ/n| ≤
      (a*(5+4*42)+κ) * (1/n * (d/n + D/d + (1+log (1+d/D))/d) + e/√(n*d)) := by
  have hd : 0 < d := hD.trans_le hdD
  have hl : 0 ≤ log (1+d/D) := log_nonneg (le_add_of_nonneg_right (by positivity))
  have ht := moment_bound hn hD hd ha (by norm_num : (0:ℝ) ≤ 42) (by positivity)
    hk hl (absorb hn hD hdD hcut he heH) first second
  rw [show e * √(d/n) / d = e / √(n*d) by
    rw [sqrt_mul hn.le, sqrt_div hd.le]
    field_simp
    simp [sq_sqrt hd.le]] at ht
  exact (expected_log_error s p g hD hp hg).trans ht

/-- Upper bound on the ordinary error term inside a single block. -/
theorem block_ordinary (h : Blocks n D H r N) {d : ℝ} (i : ℕ)
    (lo : r i / 2 ≤ d) (hi : d ≤ r i) :
    1/n * (d/n + D/d + (1+log (1+d/D))/d) ≤ 2 * base n D (r i) i / n := by
  have hn := h.npos
  have hD : 0 < D := by linarith [h.Dge]
  have hr := h.pos i
  have hd : 0 < d := by linarith
  have rad (j : ℕ) : r j = (2:ℝ)^(j+1)*D := by
    induction j with
    | zero => simpa using h.first
    | succ j ih => rw [h.twice, ih, pow_succ 2 (j+1)]; ring
  have hlog : log (1+d/D) ≤ (i:ℝ) + 2 := by
    have hpow : 1+d/D ≤ (2:ℝ)^(i+2) := by
      have h1 : 1 ≤ (2:ℝ)^(i+1) := one_le_pow₀ (by norm_num)
      have h2 : d/D ≤ (2:ℝ)^(i+1) := (div_le_iff₀ hD).mpr (hi.trans_eq (rad i))
      rw [pow_succ 2 (i+1)]
      linarith
    have h3 := Real.log_le_log (by positivity) hpow
    rw [log_pow, Nat.cast_add, Nat.cast_ofNat] at h3
    have h4 : log (2:ℝ) ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith [mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ (i:ℝ)+2)]
  have ht : D/d ≤ 2*(D/r i) := by field_simp; nlinarith
  have hl : (1+log (1+d/D))/d ≤ 2*(((i:ℝ)+3)/r i) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hd hr]
    nlinarith [mul_le_mul_of_nonneg_right hlog hr.le,
      mul_le_mul_of_nonneg_left lo (by positivity : 0 ≤ (i:ℝ)+3)]
  rw [one_div, inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ hn.le
  unfold base
  linarith [div_le_div_of_nonneg_right hi hn.le, div_nonneg hr.le hn.le]

/-- Pass from the row estimate in (19) to the block hypothesis in
    'uniform_expansion'. The weights can be expected visits at each
    state-action pair within the block. -/
theorem block_error {ι : Type*} (s : Finset ι) (w e d G : ι → ℝ)
    (h : Blocks n D H r N) (i : ℕ) {B κ : ℝ} (hB : 0 ≤ B)
    (hw : ∀ j ∈ s, 0 ≤ w j) (he : ∀ j ∈ s, 0 ≤ e j)
    (bounds : ∀ j ∈ s, r i / 2 ≤ d j ∧ d j ≤ r i)
    (row : ∀ j ∈ s, |G j - κ/n| ≤ B *
      (1/n * (d j/n + D/d j + (1+log (1+d j/D))/d j) + e j/√(n*d j))) :
    |(∑ j ∈ s, w j * G j) - κ / n * (∑ j ∈ s, w j)| ≤ B *
      (2 * base n D (r i) i * ((∑ j ∈ s, w j) / n) +
        √2 * (∑ j ∈ s, w j * e j) / √(n * r i)) := by
  have hn := h.npos
  have hr := h.pos i
  rw [mul_sum, ← sum_sub_distrib, total_div, mul_sum, mul_sum, total_div,
    ← sum_add_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro j hj
  have hwj := hw j hj
  have hej := he j hj
  obtain ⟨lo,hi⟩ := bounds j hj
  have hd : 0 < d j := by linarith
  have hu : √(n * r i) ≤ √2 * √(n * d j) := by
    rw [← sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    exact sqrt_le_sqrt (by nlinarith)
  have extra : e j/√(n*d j) ≤ √2 * e j / √(n*r i) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hu hej]
  rw [mul_comm (κ/n), ← mul_sub, abs_mul, abs_of_nonneg hwj]
  apply (mul_le_mul_of_nonneg_left (row j hj) hwj).trans
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add (block_ordinary h i lo hi) extra) hB) hwj).trans
  apply le_of_eq
  ring

/-- The expected number of visits is controlled by the linear lower
    drift and the total progress available on entry into a block. -/
theorem visit_bound {ι : Type*} (s : Finset ι) (w d μ : ι → ℝ)
    {R a : ℝ} (hn : 0 < n) (hr : 0 < R) (ha : 0 < a)
    (hw : ∀ j ∈ s, 0 ≤ w j) (hd : ∀ j ∈ s, R / 2 ≤ d j)
    (lower : ∀ j ∈ s, a * (d j/n) ≤ μ j)
    (spent : (∑ j ∈ s, w j * μ j) ≤ R) :
    (∑ j ∈ s, w j) ≤ (2/a)*n := by
  have hi : (∑ j ∈ s, w j) * (a * (R/2/n)) ≤ R := by
    rw [sum_mul]
    refine (sum_le_sum ?_).trans spent
    intro j hj
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (hd j hj) hn.le) ha.le).trans (lower j hj)) (hw j hj)
  have he : R = ((2/a)*n) * (a * (R/2/n)) := by field_simp
  exact le_of_mul_le_mul_right (hi.trans_eq he) (by positivity : 0 < a * (R/2/n))

/-- Analytical chain from finite transition moments and occupation bounds
    to the uniform expansion (3), when H² ≤ n D. The row indices j may
    encode state-action pairs; w j denotes expected visits before stopping.
    The assumptions spent, budget, tel, terminal and cost are the residual
    stochastic inputs. In particular this does not assert their validity
    for a concrete implementation of the genetic algorithm. -/
theorem expansion_from_occupations {ι υ : Type*}
    (S : ℕ → Finset ι) (Y : Finset υ) (p g : ι → υ → ℝ) (w d e : ι → ℝ)
    (h : Blocks n D H r N) {a A κ C J start Lend : ℝ}
    (ha : 0 < a) (hA : 0 ≤ A) (hk : 0 < κ)
    (hw : ∀ j, 0 ≤ w j) (he : ∀ j, 0 ≤ e j) (heH : ∀ j, e j ≤ 14*H)
    (hp : ∀ j, ∀ y ∈ Y, 0 ≤ p j y) (hg : ∀ j, ∀ y ∈ Y, 0 ≤ g j y ∧ g j y ≤ d j)
    (bounds : ∀ i ∈ range N, ∀ j ∈ S i, r i/2 ≤ d j ∧ d j ≤ r i)
    (lower : ∀ j, a*(d j/n) ≤ ∑ y ∈ Y, p j y * g j y)
    (first : ∀ j, |(∑ y ∈ Y, p j y * g j y) - κ*(d j/n)| ≤
      A*((d j/n)^2 + e j*√(d j/n)))
    (second : ∀ j, (∑ y ∈ Y, p j y * (g j y)^2) ≤ A*(d j/n + (e j*√(d j/n))^2))
    (spent : ∀ i ∈ range N, (∑ j ∈ S i, w j * ∑ y ∈ Y, p j y * g j y) ≤ r i)
    (budget : ∀ i ∈ range N, (∑ j ∈ S i, w j * e j) ≤ r i + H)
    (tel : (∑ i ∈ range N, ∑ j ∈ S i, w j * ∑ y ∈ Y,
      p j y * (log (1+d j/D) - log (1+(d j-g j y)/D))) = log (1+start/D) - Lend)
    (terminal : |Lend| ≤ log 2)
    (cost : |J - ∑ i ∈ range N, ∑ j ∈ S i, w j| ≤ C*n) :
    |J - κ⁻¹*n*log (1+start/D)| ≤
      (C + κ⁻¹ * ((A*(5+4*42)+κ) * (2*9*(2/a) + 20) + log 2)) * n := by
  have hn := h.npos
  have hD : 0 < D := by linarith [h.Dge]
  have hB : 0 ≤ A*(5+4*42)+κ := by positivity
  refine uniform_expansion h (by positivity : 0 ≤ 2/a) hB hk ?_ budget ?_ tel terminal cost
  · intro i hi
    exact visit_bound (S i) w d (fun j => ∑ y ∈ Y, p j y * g j y)
      hn (h.pos i) ha (fun j _ => hw j) (fun j hj => (bounds i hi j hj).1)
      (fun j _ => lower j) (spent i hi)
  intro i hi
  refine block_error (S i) w e d
    (fun j => ∑ y ∈ Y, p j y * (log (1+d j/D) - log (1+(d j-g j y)/D)))
    h i hB (fun j _ => hw j) (fun j _ => he j) (bounds i hi) ?_
  intro j hj
  have hrad (k : ℕ) : 2*D ≤ r k := by
    induction k with
    | zero => exact h.first.ge
    | succ k ih => rw [h.twice]; linarith
  have hdD : D ≤ d j := by linarith [(bounds i hi j hj).1, hrad i]
  exact one_step Y (p j) (g j) hn hD hdD hA hk.le h.cutoff
    (he j) (heH j) (hp j) (hg j) (first j) (second j)

end OneMax.Drift

