import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Finite moment estimates for Lemma 1, Section 6.1.
Rows include zero-length mutations, whose progress is zero. Dividing the
unconditional moments by q implements conditioning on a positive length.
The estimates use only the marginal moments, even for dependent mutants. -/

namespace OneMax.Moments

open Finset Real

variable {Ω : Type*} {s : Finset Ω} {p Δ : Ω → ℝ} {m : ℕ} {z q c κ : ℝ}

/-- The selected offspring cannot improve by more than the largest
    number of beneficial flips seen in one of the mutants. -/
theorem max_square (Y : Fin m → ℝ) {x μ : ℝ}
    (hx : 0 ≤ x) (hit : ∃ i, x ≤ Y i) :
    x^2 ≤ 2*μ^2 + 2 * ∑ i, (Y i-μ)^2 := by
  obtain ⟨i, hi⟩ := hit
  have hv : (Y i-μ)^2 ≤ ∑ j, (Y j-μ)^2 :=
    single_le_sum (f := fun j => (Y j-μ)^2) (fun j _ => sq_nonneg _) (mem_univ i)
  nlinarith [sq_nonneg (Y i-2*μ)]

/-- For a binomial marginal Yᵢ the expected squared deviation is at
    most its mean m z. No joint distribution assumption is needed. -/
theorem raw_second (Y : Ω → Fin m → ℝ)
    (hp : ∀ w ∈ s, 0 ≤ p w) (norm : ∑ w ∈ s, p w = 1)
    (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hd : ∀ w ∈ s, 0 ≤ Δ w)
    (hit : ∀ w ∈ s, ∃ i, Δ w ≤ Y w i)
    (variance : ∀ i, (∑ w ∈ s, p w * (Y w i - m*z)^2) ≤ m*z) :
    (∑ w ∈ s, p w * (Δ w)^2) ≤ 4 * (m:ℝ)^2 * z := by
  have hb : (∑ w ∈ s, p w * ∑ i, (Y w i-m*z)^2) ≤ (m:ℝ) * (m*z) := by
    simp only [mul_sum]
    rw [sum_comm]
    apply (sum_le_sum (s := univ) (fun i _ => variance i)).trans
    simp
  have h1 : (∑ w ∈ s, p w * (Δ w)^2) ≤
      ∑ w ∈ s, (p w * (2*(m*z)^2) + 2*(p w * ∑ i, (Y w i-m*z)^2)) := by
    apply sum_le_sum
    intro w hw
    have hm := max_square (Y w) (μ := m*z) (hd w hw) (hit w hw)
    apply (mul_le_mul_of_nonneg_left hm (hp w hw)).trans
    apply le_of_eq
    ring
  rw [sum_add_distrib, ← sum_mul, norm, ← mul_sum] at h1
  nlinarith only [h1, hb, mul_nonneg (sq_nonneg (m:ℝ))
    (show 0 ≤ z - z^2 by nlinarith)]

/-- Jensen's inequality for the square, via a finite sum of squares. -/
theorem square_mean (hp : ∀ w ∈ s, 0 ≤ p w) (norm : ∑ w ∈ s, p w = 1) :
    (∑ w ∈ s, p w * Δ w)^2 ≤ ∑ w ∈ s, p w * (Δ w)^2 := by
  let μ := ∑ w ∈ s, p w * Δ w
  have h : (∑ w ∈ s, (2*μ*(p w * Δ w) - p w * μ^2)) ≤
      ∑ w ∈ s, p w * (Δ w)^2 := by
    apply sum_le_sum
    intro w hw
    nlinarith only [mul_nonneg (hp w hw) (sq_nonneg (Δ w-μ))]
  rw [sum_sub_distrib, ← mul_sum, ← sum_mul, norm] at h
  unfold μ at h
  linarith

/-- First two moment bounds after conditioning, for every action. -/
theorem conditional_bounds (hq : 1/2 ≤ q) (hz : 0 ≤ z)
    (hp : ∀ w ∈ s, 0 ≤ p w) (norm : ∑ w ∈ s, p w = 1)
    (raw : (∑ w ∈ s, p w * (Δ w)^2) ≤ 4*(m:ℝ)^2*z) :
    (∑ w ∈ s, p w * (Δ w)^2)/q ≤ 8*(m:ℝ)^2*z ∧
    (∑ w ∈ s, p w * Δ w)/q ≤ 4*m*√z := by
  have hq0 : 0 < q := by linarith
  constructor
  · rw [div_le_iff₀ hq0]
    linarith [mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 8*(m:ℝ)^2*z)]
  · have hs := (square_mean (Δ := Δ) hp norm).trans raw
    have he : (2*(m:ℝ)*√z)^2 = 4*(m:ℝ)^2*z := by
      rw [mul_pow, sq_sqrt hz]; ring
    have hu : (∑ w ∈ s, p w * Δ w) ≤ 2*(m:ℝ)*√z := by
      nlinarith [show 0 ≤ 2*(m:ℝ)*√z by positivity]
    rw [div_le_iff₀ hq0]
    linarith [mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 4*m*√z)]

/-- A marginal mean and a factorial second moment imply the
    variance estimate used above. For Bin(d,m/n) the factorial
    moment d(d-1)(m/n)² is bounded by (m z)². -/
theorem marginal_variance (Y : Ω → ℝ) {μ : ℝ}
    (norm : ∑ w ∈ s, p w = 1)
    (mean : ∑ w ∈ s, p w * Y w = μ)
    (factorial : (∑ w ∈ s, p w * (Y w * (Y w-1))) ≤ μ^2) :
    (∑ w ∈ s, p w * (Y w - μ)^2) ≤ μ := by
  have he : (∑ w ∈ s, p w * (Y w - μ)^2) =
      ∑ w ∈ s, (p w * (Y w * (Y w-1)) + (1-2*μ)*(p w * Y w) + p w * μ^2) := by
    apply sum_congr rfl
    intro w _
    ring
  rw [he, sum_add_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, mean, norm]
  linarith

/-- When m = 1, isolate the single-flip success indicator I. The
    remaining contribution is bounded by Y(Y-1), since at least
    two incorrect bits must flip for any longer profitable mutation. -/
theorem single_action (Y I : Ω → ℝ) {a : ℝ}
    (hq : 1/2 ≤ q) (hz : 0 ≤ z) (hp : ∀ w ∈ s, 0 ≤ p w)
    (success : (∑ w ∈ s, p w * I w) = q*(a*z))
    (leading : |a-κ| ≤ 2*z)
    (point : ∀ w ∈ s, I w ≤ Δ w ∧ Δ w ≤ I w + Y w*(Y w-1))
    (factorial : (∑ w ∈ s, p w * (Y w * (Y w-1))) ≤ z^2) :
    |(∑ w ∈ s, p w * Δ w)/q - κ*z| ≤ 4*z^2 := by
  have hq0 : 0 < q := by linarith
  have lb : a*z ≤ (∑ w ∈ s, p w * Δ w)/q := by
    rw [le_div_iff₀ hq0, mul_comm, ← success]
    exact sum_le_sum fun w hw => mul_le_mul_of_nonneg_left (point w hw).1 (hp w hw)
  have ub : (∑ w ∈ s, p w * Δ w)/q ≤ a*z + 2*z^2 := by
    rw [div_le_iff₀ hq0]
    have h : (∑ w ∈ s, p w * Δ w) ≤
        ∑ w ∈ s, (p w * I w + p w * (Y w * (Y w-1))) := by
      apply sum_le_sum
      intro w hw
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (point w hw).2 (hp w hw)
    rw [sum_add_distrib, success] at h
    linarith [mul_le_mul_of_nonneg_right hq (sq_nonneg z)]
  obtain ⟨l,u⟩ := abs_le.mp leading
  exact abs_le.mpr ⟨by linarith [mul_le_mul_of_nonneg_right l hz, sq_nonneg z],
    by linarith [mul_le_mul_of_nonneg_right u hz]⟩

/-- End of the moment argument in (10). The sharper one-mutant
    bound is needed only when m=1. -/
theorem lemma_one_upper (Y : Ω → Fin m → ℝ)
    (hm : 1 ≤ m) (hc : (m:ℝ) ≤ c) (hq : 1/2 ≤ q)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hk : 0 ≤ κ) (hk1 : κ ≤ 1)
    (hp : ∀ w ∈ s, 0 ≤ p w) (norm : ∑ w ∈ s, p w = 1)
    (hd : ∀ w ∈ s, 0 ≤ Δ w)
    (hit : ∀ w ∈ s, ∃ i, Δ w ≤ Y w i)
    (mean : ∀ i, ∑ w ∈ s, p w * Y w i = m*z)
    (factorial : ∀ i, (∑ w ∈ s, p w * (Y w i * (Y w i-1))) ≤ (m*z)^2)
    (unit : m = 1 → ∃ (I : Ω → ℝ) (a : ℝ) (i : Fin m),
      (∑ w ∈ s, p w * I w) = q*(a*z) ∧ |a-κ| ≤ 2*z ∧
      ∀ w ∈ s, I w ≤ Δ w ∧ Δ w ≤ I w + Y w i * (Y w i-1)) :
    let b := (c-1)*√z
    let G := (∑ w ∈ s, p w * Δ w)/q
    G ≤ 4*c*√z ∧
    (∑ w ∈ s, p w * (Δ w)^2)/q ≤ 32*(z+b^2) ∧
    |G - κ*z| ≤ 8*(z^2+b) := by
  have var (i : Fin m) : (∑ w ∈ s, p w * (Y w i - m*z)^2) ≤ m*z :=
    marginal_variance (fun w => Y w i) norm (mean i) (factorial i)
  have raw := raw_second Y hp norm hz hz1 hd hit var
  obtain ⟨second,first⟩ := conditional_bounds hq hz hp norm raw
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hb : 0 ≤ (c-1)*√z := mul_nonneg (by linarith) (sqrt_nonneg _)
  refine ⟨by linarith [mul_le_mul_of_nonneg_right hc (sqrt_nonneg z)], ?_⟩
  by_cases h : m = 1
  · obtain ⟨I,a,i,success,leading,point⟩ := unit h
    have hf : (∑ w ∈ s, p w * (Y w i * (Y w i-1))) ≤ z^2 := by
      apply (factorial i).trans
      rw [h, Nat.cast_one, one_mul]
    have hs := single_action (fun w => Y w i) I hq hz hp success leading point hf
    rw [h, Nat.cast_one] at second
    exact ⟨by linarith [sq_nonneg ((c-1)*√z)], by linarith [sq_nonneg z]⟩
  have hm2 : (2:ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  have hmz : (m:ℝ)*√z ≤ 2*((c-1)*√z) := by
    linarith [mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ 2*(c-1) by linarith) (sqrt_nonneg z)]
  have hs : ((m:ℝ)*√z)^2 ≤ (2*((c-1)*√z))^2 := by
    exact pow_le_pow_left₀ (by positivity) hmz _
  rw [mul_pow (m:ℝ), sq_sqrt hz] at hs
  refine ⟨by linarith, abs_le.mpr ⟨?_, ?_⟩⟩
  · have gg : 0 ≤ (∑ w ∈ s, p w * Δ w)/q := div_nonneg
      (sum_nonneg fun w hw => mul_nonneg (hp w hw) (hd w hw)) (by linarith)
    have sz : z ≤ √z := by nlinarith [sq_sqrt hz, sqrt_nonneg z]
    linarith [mul_le_mul_of_nonneg_right hk1 hz,
      mul_le_mul_of_nonneg_right hm2 (sqrt_nonneg z), sq_nonneg z]
  · linarith [mul_nonneg hk hz, sq_nonneg z]

/-- Recover the two required marginal moments directly from single-bit
    and two-bit inclusion probabilities within one mutant. For d incorrect
    positions and P = m/n this gives d P = m z. -/
theorem bit_moments {d : ℕ} (I : Ω → Fin d → ℝ) {P : ℝ}
    (indicator : ∀ w ∈ s, ∀ i, I w i * I w i = I w i)
    (marginal : ∀ i, ∑ w ∈ s, p w * I w i = P)
    (pair : ∀ i j, i ≠ j → ∑ w ∈ s, p w * (I w i * I w j) = P^2) :
    let Y (w : Ω) := ∑ i, I w i
    (∑ w ∈ s, p w * Y w) = d*P ∧
    (∑ w ∈ s, p w * (Y w * (Y w-1))) ≤ (d*P)^2 := by
  let Y (w : Ω) := ∑ i, I w i
  have h1 : (∑ w ∈ s, p w * Y w) = d*P := by
    unfold Y
    simp only [mul_sum]
    rw [sum_comm]
    simp [marginal]
  have hrow (i : Fin d) :
      (∑ w ∈ s, p w * (I w i * Y w)) ≤ (d:ℝ)*P^2 + P := by
    unfold Y
    simp only [mul_sum]
    rw [sum_comm]
    apply le_trans (b := ∑ j : Fin d, (P^2 + if j = i then P else 0))
    · refine sum_le_sum ?_
      intro j _
      by_cases h : i = j
      · subst j
        have he : (∑ w ∈ s, p w * (I w i * I w i)) = P := by
          rw [← marginal i]
          apply sum_congr rfl
          intro w hw
          rw [indicator w hw i]
        rw [he, if_pos rfl]
        linarith [sq_nonneg P]
      · rw [pair i j h, if_neg (Ne.symm h), add_zero]
    · simp [sum_add_distrib]
  have h2 : (∑ w ∈ s, p w * (Y w * Y w)) ≤ (d:ℝ)*((d:ℝ)*P^2 + P) := by
    have he : (∑ w ∈ s, p w * (Y w * Y w)) =
        ∑ i, ∑ w ∈ s, p w * (I w i * Y w) := by
      rw [sum_comm (s := univ)]
      apply sum_congr rfl
      intro w _
      rw [← mul_sum, ← sum_mul]
    rw [he]
    apply (sum_le_sum (s := univ) (fun i _ => hrow i)).trans
    simp [mul_add]
  refine ⟨h1, ?_⟩
  change (∑ w ∈ s, p w * (Y w * (Y w-1))) ≤ _
  simp only [mul_sub, mul_one, sum_sub_distrib, h1]
  linarith

/-- Markov step for m≥2. Here p is the distribution of positive lengths,
    μ is m, and G is expected progress conditional on each length.
    The hit and crossover estimates enter through the short-row bound. -/
theorem short_progress {μ u : ℝ} (K G : Ω → ℝ)
    (hm : 0 < μ) (hu : 0 ≤ u) (hz : 0 ≤ z)
    (hp : ∀ w ∈ s, 0 ≤ p w) (norm : ∑ w ∈ s, p w = 1)
    (hk : ∀ w ∈ s, 0 ≤ K w) (hg : ∀ w ∈ s, 0 ≤ G w)
    (mean : (∑ w ∈ s, p w * K w) ≤ 5*μ/3)
    (short : ∀ w ∈ s, K w ≤ 2*μ → u*z ≤ G w) :
    (u/6)*z ≤ ∑ w ∈ s, p w * G w := by
  have h : (∑ w ∈ s, (2*μ*(p w * G w) + u*z*(p w * K w))) ≥
      ∑ w ∈ s, (2*μ*u*z) * p w := by
    apply sum_le_sum
    intro w hw
    have hu0 : 0 ≤ u*z := mul_nonneg hu hz
    have hb : 2*μ*u*z ≤ 2*μ*G w + u*z*K w := by
      by_cases hs : K w ≤ 2*μ
      · linarith [mul_le_mul_of_nonneg_left (short w hw hs) hm.le,
          mul_nonneg hu0 (hk w hw)]
      · linarith [mul_le_mul_of_nonneg_left (not_le.mp hs).le hu0,
          mul_nonneg hm.le (hg w hw)]
    linarith only [mul_le_mul_of_nonneg_left hb (hp w hw)]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, norm] at h
  apply le_of_mul_le_mul_left _ hm
  linarith [mul_le_mul_of_nonneg_left mean (mul_nonneg hu hz)]

/-- The single-bit probability has the required leading coefficient.
    This discharges the numerical approximation in the unit-action case
    for the actual OneMax formula, whenever z ≥ 1/n. -/
theorem single_coefficient (n : ℕ) (hn : 2 ≤ n) (hz : 1 / (n:ℝ) ≤ z) :
    |(1 - 1 / (n:ℝ))^(n-1) / (1 - (1 - 1 / (n:ℝ))^n) - 1/(exp 1 - 1)| ≤ 2*z := by
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  let x := 1 / (n:ℝ)
  let A := (1-x)^(n-1)
  let t := exp (-1)
  have hx : 0 < x := by unfold x; positivity
  have hx1 : x < 1 := (div_lt_iff₀ hn0).mpr (by linarith)
  have hA0 : 0 ≤ A := pow_nonneg (by linarith) _
  have hA1 : A ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have ht0 : 0 < t := exp_pos _
  have ht : t ≤ 1/2 := by
    unfold t
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (1:ℝ)])
  have hs : (1-x)^n = (1-x)*A := by
    unfold A
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have hu : (1-x)*A ≤ t := by
    rw [← hs]
    apply (pow_le_pow_left₀ (by linarith : 0 ≤ 1-x)
      (show 1-x ≤ exp (-x) by linarith [add_one_le_exp (-x)]) n).trans
    rw [← exp_nat_mul, show (n:ℝ)*(-x) = -1 by unfold x; field_simp]
  have hl : t ≤ A := by
    have hm : 0 < (n:ℝ)-1 := by linarith
    have hbase : 1 / (1-x) ≤ exp (1/((n:ℝ)-1)) := by
      rw [show 1 / (1-x) = 1/((n:ℝ)-1) + 1 by
        unfold x; field_simp; ring]
      exact add_one_le_exp _
    have hp : 0 < 1-x := by linarith
    have hb := pow_le_pow_left₀ (by positivity : 0 ≤ 1/(1-x)) hbase (n-1)
    rw [div_pow, one_pow, ← exp_nat_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
      show ((n:ℝ)-1)*(1/((n:ℝ)-1)) = 1 by field_simp] at hb
    unfold t
    rw [exp_neg, ← one_div, div_le_iff₀ (exp_pos _)]
    simpa only [A, mul_comm] using ((div_le_iff₀ (pow_pos hp _)).mp hb)
  have ht' : 0 < 1-t := by linarith
  have hq : 0 < 1-(1-x)*A := by linarith
  have he : 1/(exp 1 - 1) = t/(1-t) := by
    have he1 : 1 < exp 1 := by linarith [add_one_le_exp (1:ℝ)]
    unfold t
    rw [exp_neg]
    field_simp
  change |A / (1 - (1-x)^n) - 1/(exp 1-1)| ≤ 2*z
  rw [hs, he, div_sub_div _ _ hq.ne' ht'.ne', abs_div, abs_of_pos (mul_pos hq ht'),
     div_le_iff₀ (mul_pos hq ht')]
  have hQ : 1/2 ≤ 1-(1-x)*A := by linarith
  have h1 : x*A ≤ x := by nlinarith
  have h2 : t*(x*A) ≤ x*(1-t) := by nlinarith [mul_le_mul_of_nonneg_left h1 ht0.le]
  have h3 : x*(1-t) ≤ 2*z*((1-(1-x)*A)*(1-t)) := by
    have hh : x ≤ 2*z*(1-(1-x)*A) := by
      change x ≤ z at hz
      nlinarith
    linarith only [mul_le_mul_of_nonneg_right hh ht'.le]
  apply abs_le.mpr
  constructor
  · linarith
  · linarith [mul_le_mul_of_nonneg_right h1 ht'.le]

end OneMax.Moments

