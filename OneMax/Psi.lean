import OneMax.GridLimit
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp

/-!
# Dyadic grids in Corollary 2

The two subsequences can be separated without solving the stationary
point equation. Outside the central grid points, ψ ≤ min(x, 1/x) suffices.
-/
open OneMax.Threshold OneMax.Threshold.Grid Filter Topology
noncomputable section
namespace OneMax.Psi

private theorem expneg : 0.36 < Real.exp (-1) ∧ Real.exp (-1) < 0.37 := by
  rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos _), div_lt_iff₀ (Real.exp_pos _)]
  constructor <;> linarith only [Real.exp_one_gt_d9, Real.exp_one_lt_d9]

private theorem sqrtb : 1.41 < Real.sqrt 2 ∧ Real.sqrt 2 < 1.42 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hp := Real.sqrt_nonneg 2
  constructor <;> nlinarith

theorem separate : 0.62 < psi 1 ∧ 0.60 < psi (Real.sqrt 2) ∧
    psi (Real.sqrt 2) < 0.62 ∧ psi (1 / Real.sqrt 2) < 0.60 := by
  have hp : 0 < Real.sqrt 2 := by linarith [sqrtb.1]
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  obtain ⟨he, he'⟩ := expneg
  obtain ⟨h1, h2⟩ := sqrtb
  have ht : Real.exp (-2) = Real.exp (-1) ^ 2 := by
    rw [show (-2 : ℝ) = -1 + -1 by norm_num, Real.exp_add, sq]
  have hf : 0.6 < Real.exp (-(1 / 2)) := by
    have hh : Real.exp (-(1 / 2)) ^ 2 = Real.exp (-1) := by
      rw [sq, ← Real.exp_add]
      norm_num
    nlinarith [Real.exp_pos (-(1 / 2))]
  unfold psi
  rw [one_pow, div_one, hs, ht, lt_div_iff₀ hp, div_lt_iff₀ hp,
    div_pow, one_pow, hs, div_lt_iff₀ (one_div_pos.mpr hp), ← mul_div_assoc,
    mul_one, lt_div_iff₀ hp]
  refine ⟨by linarith, by nlinarith, by nlinarith, ?_⟩
  nlinarith [mul_pos (sub_pos.mpr hf) hp]

private theorem small {x : ℝ} (hx : 0 < x) (hle : x ≤ 1 / 2) :
    psi x ≤ 1 / 2 := (psi_bounds hx).2.1.trans hle

private theorem large {x : ℝ} (hx : 2 ≤ x) : psi x ≤ 1 / 2 := by
  have hp : 0 < x := by linarith
  exact (psi_bounds hp).2.2.trans ((div_le_div_iff₀ hp (by norm_num)).mpr (by linarith))

private theorem dyadic_le {i j : ℕ} (h : i < j) :
    (2 : ℝ) ^ i * 2 ≤ 2 ^ j := by
  rw [← pow_succ]
  exact pow_le_pow_right₀ (by norm_num) h

theorem first_grid (i j : ℕ) : psi ((2 : ℝ) ^ i / 2 ^ j) ≤ psi 1 := by
  have hj : 0 < (2 : ℝ) ^ j := by positivity
  have hx : 0 < (2 : ℝ) ^ i / 2 ^ j := by positivity
  have hw : (1 : ℝ) / 2 ≤ psi 1 := by linarith [separate.1]
  rcases lt_trichotomy i j with hi | hi | hi
  · exact (small hx ((div_le_iff₀ hj).mpr (by linarith [dyadic_le hi]))).trans hw
  · rw [hi, div_self hj.ne']
  · exact (large ((le_div_iff₀ hj).mpr (by linarith [dyadic_le hi]))).trans hw

theorem second_grid (i j : ℕ) :
    psi ((2 : ℝ) ^ i / (Real.sqrt 2 * 2 ^ j)) ≤ psi (Real.sqrt 2) := by
  have hp : 0 < Real.sqrt 2 := by positivity
  have hj : 0 < (2 : ℝ) ^ j := by positivity
  have hd := mul_pos hp hj
  have hx := div_pos (show (0 : ℝ) < 2 ^ i by positivity) hd
  have hw : (1 : ℝ) / 2 ≤ psi (Real.sqrt 2) := by linarith [separate.2.1]
  have h1 := mul_lt_mul_of_pos_right sqrtb.1 hj
  have h2 := mul_lt_mul_of_pos_right sqrtb.2 hj
  rcases lt_trichotomy i j with hi | hi | hi
  · exact (small hx ((div_le_iff₀ hd).mpr (by linarith [dyadic_le hi]))).trans hw
  · rw [hi, div_mul_eq_div_div_swap, div_self hj.ne']
    exact (separate.2.2.2).le.trans (by linarith [separate.2.1])
  · by_cases he : i = j+1
    · have hv : (2 : ℝ) ^ i / (Real.sqrt 2 * 2 ^ j) = Real.sqrt 2 := by
        rw [he, pow_succ, div_eq_iff hd.ne', ← mul_assoc, ← sq,
          Real.sq_sqrt (by norm_num), mul_comm]
      rw [hv]
    · have hq := dyadic_le (show j+1 < i by omega)
      rw [pow_succ] at hq
      exact (large ((le_div_iff₀ hd).mpr (by linarith))).trans hw

/-- The asymptotic target in (7) for a possibly changing action grid. -/
def target (G : ℕ → Grid ℕ) (k : ℝ) (n : ℕ) : ℝ :=
  1 / (k * (G n).A.sup' (G n).nonempty (fun m => psi (scale n m)))

def Dyadic (G : ℕ → Grid ℕ) : Prop :=
  ∀ᶠ n in atTop, ∀ m, m ∈ (G n).A ↔ 1 < m ∧ m < n ∧ ∃ i : ℕ, m = 2 ^ i

private theorem sq4 (j : ℕ) : Real.sqrt (↑((4 : ℕ) ^ j)) = 2 ^ j := by
  rw [Nat.cast_pow, Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul,
    mul_comm, pow_mul, Real.sqrt_sq (by positivity)]

private theorem scaleA (i j : ℕ) : scale (4 ^ j) (2 ^ i) = (2 : ℝ) ^ i / 2 ^ j := by
  rw [scale, sq4, Nat.cast_pow, Nat.cast_ofNat]

private theorem scaleB (i j : ℕ) :
    scale (2 * 4 ^ j) (2 ^ i) = (2 : ℝ) ^ i / (Real.sqrt 2 * 2 ^ j) := by
  rw [scale, Nat.cast_mul, Real.sqrt_mul (by positivity), sq4, Nat.cast_pow,
    Nat.cast_ofNat]

private theorem seqA : Tendsto (fun j : ℕ => (4 : ℕ) ^ j) atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_id
  intro j
  change j ≤ 4 ^ j
  induction j with
  | zero => simp
  | succ j ih =>
    have hp : 0 < (4 : ℕ) ^ j := by positivity
    rw [pow_succ]
    omega

private theorem seqB : Tendsto (fun j : ℕ => 2 * (4 : ℕ) ^ j) atTop atTop :=
  tendsto_atTop_mono (f := fun j : ℕ => (4 : ℕ) ^ j)
    (g := fun j : ℕ => 2 * (4 : ℕ) ^ j) (fun j => by omega) seqA

private theorem powers {j : ℕ} (hj : 0 < j) : 1 < 2 ^ j ∧ 2 ^ j < 4 ^ j := by
  cases j with
  | zero => omega
  | succ j =>
    have hp : 0 < (2 : ℕ) ^ j := by positivity
    have hl : (2 : ℕ) ^ j ≤ 4 ^ j := Nat.pow_le_pow_left (by norm_num) j
    rw [pow_succ, pow_succ]
    omega

theorem exact_targets {G : ℕ → Grid ℕ} (h : Dyadic G) (k : ℝ) :
    ∀ᶠ j : ℕ in atTop,
      target G k (4 ^ j) = 1 / (k * psi 1) ∧
      target G k (2 * 4 ^ j) = 1 / (k * psi (Real.sqrt 2)) := by
  filter_upwards [seqA.eventually h, seqB.eventually h, eventually_gt_atTop 0] with j hA hB hj
  obtain ⟨h1, h2⟩ := powers hj
  have hp : 0 < (2 : ℝ) ^ j := by positivity
  have hd := mul_pos (show 0 < Real.sqrt 2 by positivity) hp
  have hmA : 2 ^ j ∈ (G (4 ^ j)).A := (hA _).mpr ⟨h1, h2, j, rfl⟩
  have hmB : 2 ^ (j+1) ∈ (G (2 * 4 ^ j)).A := by
    apply (hB _).mpr
    rw [pow_succ]
    exact ⟨by omega, by omega, j+1, (pow_succ _ _).symm⟩
  have hsA : (G (4 ^ j)).A.sup' (G (4 ^ j)).nonempty
      (fun m => psi (scale (4 ^ j) m)) = psi 1 := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro m hm
      obtain ⟨i, rfl⟩ := ((hA m).mp hm).2.2
      rw [scaleA]
      exact first_grid i j
    · have hle := Finset.le_sup' (fun m => psi (scale (4 ^ j) m)) hmA
      simpa only [scaleA, div_self hp.ne'] using hle
  have hsB : (G (2 * 4 ^ j)).A.sup' (G (2 * 4 ^ j)).nonempty
      (fun m => psi (scale (2 * 4 ^ j) m)) = psi (Real.sqrt 2) := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro m hm
      obtain ⟨i, rfl⟩ := ((hB m).mp hm).2.2
      rw [scaleB]
      exact second_grid i j
    · have hle := Finset.le_sup' (fun m => psi (scale (2 * 4 ^ j) m)) hmB
      have hv : scale (2 * 4 ^ j) (2 ^ (j+1)) = Real.sqrt 2 := by
        rw [scaleB, pow_succ, div_eq_iff hd.ne', ← mul_assoc, ← sq,
          Real.sq_sqrt (by norm_num), mul_comm]
      simpa only [hv] using hle
  unfold target
  rw [hsA, hsB]
  exact ⟨rfl, rfl⟩

/-- Corollary 2 (dyadic part). Equation (7) is the only analytic input.
Both subsequential limits are derived, including their strict separation. -/
theorem dyadic_nonconvergence {G : ℕ → Grid ℕ} (h : Dyadic G) {k : ℝ} (hk : 0 < k)
    (u : ℕ → ℝ) (he : Tendsto (fun n => u n - target G k n) atTop (𝓝 0)) :
    Tendsto (fun j : ℕ => u (4 ^ j)) atTop (𝓝 (1 / (k * psi 1))) ∧
    Tendsto (fun j : ℕ => u (2 * 4 ^ j)) atTop (𝓝 (1 / (k * psi (Real.sqrt 2)))) ∧
    ¬ ∃ L : ℝ, Tendsto u atTop (𝓝 L) := by
  have hm := exact_targets h k
  have hA : Tendsto (fun j : ℕ => u (4 ^ j)) atTop (𝓝 (1 / (k * psi 1))) := by
    have hn := (he.comp seqA).add
      (show Tendsto (fun _ : ℕ => 1 / (k * psi 1)) atTop (𝓝 _) from tendsto_const_nhds)
    rw [zero_add] at hn
    apply hn.congr'
    filter_upwards [hm] with j hj
    simp only [Function.comp_apply, hj.1, sub_add_cancel]
  have hB : Tendsto (fun j : ℕ => u (2 * 4 ^ j)) atTop (𝓝 (1 / (k * psi (Real.sqrt 2)))) := by
    have hn := (he.comp seqB).add
      (show Tendsto (fun _ : ℕ => 1 / (k * psi (Real.sqrt 2))) atTop (𝓝 _) from tendsto_const_nhds)
    rw [zero_add] at hn
    apply hn.congr'
    filter_upwards [hm] with j hj
    simp only [Function.comp_apply, hj.2, sub_add_cancel]
  refine ⟨hA, hB, ?_⟩
  rintro ⟨L, hl⟩
  have hlt := one_div_lt_one_div_of_lt (mul_pos hk (show 0 < psi (Real.sqrt 2)
    by linarith [separate.2.1]))
    (mul_lt_mul_of_pos_left (separate.2.2.1.trans separate.1) hk)
  exact hlt.ne ((tendsto_nhds_unique hA (hl.comp seqA)).trans
    (tendsto_nhds_unique hB (hl.comp seqB)).symm)

end OneMax.Psi

