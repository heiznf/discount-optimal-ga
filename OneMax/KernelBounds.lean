import OneMax.SmallAction
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp

/-! The scalar input bounds used in Appendix A, for the paper's exact
zero-truncated binomial formulas. No numerical oracle is used. -/
noncomputable section
namespace OneMax.KernelBounds
open Real

def omega (n : ℕ) (j : ℝ) : ℝ := (1 - j / n)^n

def q (n : ℕ) (m : ℝ) : ℝ := 1 - omega n m

def single (n : ℕ) : ℝ := (1 - 1 / (n : ℝ))^(n-1) / q n 1

def cost (n : ℕ) (m : ℝ) : ℝ :=
  m * (2 - omega n 1 - omega n (m-1)) / q n m

/-- Monotonicity in n, by Bernoulli's inequality. -/
theorem omega_step {k : ℕ} {j : ℝ} (hj : 0 ≤ j) (hk : j < k) :
    omega k j ≤ omega (k+1) j := by
  have hp : 0 < (k : ℝ) := hj.trans_lt hk
  let x := 1 - j / ((k : ℝ) + 1)
  let y := 1 - j / (k : ℝ)
  have hy : 0 < y := sub_pos.mpr ((div_lt_one hp).mpr hk)
  have hx : x ≤ 1 := sub_le_self _ (by positivity)
  have hxy : y ≤ x := sub_le_sub_left (div_le_div_of_nonneg_left hj hp (by linarith)) _
  have hp' : 0 < x := hy.trans_le hxy
  have hrel : (k : ℝ) * (x-y) = 1-x := by
    unfold x y
    field_simp
    ring
  have hpos : 0 ≤ (x-y)/y := div_nonneg (sub_nonneg.mpr hxy) hy.le
  have hb := one_add_mul_le_pow (show -2 ≤ (x-y)/y by linarith) k
  rw [show 1+(x-y)/y = x/y by field_simp; ring, div_pow] at hb
  have hmain : 1 ≤ x * (1 + k*((x-y)/y)) := by
    apply le_of_mul_le_mul_right _ hy
    have hh := mul_le_mul_of_nonneg_left hxy (sub_nonneg.mpr hx)
    have hh' := congrArg (fun s : ℝ => x*s) hrel
    rw [← mul_div_assoc, hrel]
    have heq : x*(1+(1-x)/y)*y = x*y+x*(1-x) := by field_simp
    rw [heq]
    linarith
  have hv := hmain.trans (mul_le_mul_of_nonneg_left hb hp'.le)
  rw [← mul_div_assoc, le_div_iff₀ (pow_pos hy k), one_mul, mul_comm] at hv
  unfold omega
  rw [Nat.cast_add, Nat.cast_one, pow_succ]
  exact hv

theorem omega_le_exp {n : ℕ} {j : ℝ} (hn : 0 < (n : ℝ)) (hj : j ≤ n) :
    omega n j ≤ exp (-j) := by
  have h : 1-j/n ≤ exp (-(j/n)) := by linarith [add_one_le_exp (-(j/n))]
  have hh := pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one hn).mpr hj)) h n
  rw [← exp_nat_mul, show (n : ℝ) * -(j/n) = -j by field_simp] at hh
  exact hh


theorem omega_one {n : ℕ} (hn : 100 ≤ n) : omega n 1 ≤ 0.368 := by
  have h : (100:ℝ) ≤ n := by exact_mod_cast hn
  apply (omega_le_exp (by linarith : 0 < (n:ℝ)) (by linarith : (1:ℝ) ≤ n)).trans
  rw [exp_neg, ← one_div]
  exact (div_le_iff₀ (exp_pos 1)).mpr (by linarith [exp_one_gt_d9])

theorem omega_large {n : ℕ} {j : ℝ} (hj : 2 ≤ j) (hn : j ≤ n) :
    omega n j ≤ 0.136 := by
  have h : exp (-1) ≤ 0.368 := by
    rw [exp_neg, ← one_div]
    exact (div_le_iff₀ (exp_pos 1)).mpr (by linarith [exp_one_gt_d9])
  apply (omega_le_exp (by linarith) hn).trans
  apply (Real.exp_le_exp.mpr (show -j ≤ -1 + -1 by linarith)).trans
  rw [exp_add]
  nlinarith [exp_pos (-1)]

theorem q_two {n : ℕ} (hn : 100 ≤ n) : q n 2 ≤ 0.87 := by
  have h : (0.13:ℝ) ≤ omega n 2 := by
    induction n, hn using Nat.le_induction with
    | base => norm_num [omega]
    | succ k hk ih =>
      have hk' : (100:ℝ) ≤ k := by exact_mod_cast hk
      exact ih.trans (omega_step (by norm_num) (by linarith))
  unfold q
  linarith

theorem q_one {n : ℕ} (hn : 100 ≤ n) : q n 1 ≤ 0.652 := by
  have h : (0.348:ℝ) ≤ omega n 1 := by
    have hn10 : 10 ≤ n := by omega
    clear hn
    induction n, hn10 using Nat.le_induction with
    | base => norm_num [omega]
    | succ k hk ih =>
      have hk' : (10:ℝ) ≤ k := by exact_mod_cast hk
      exact ih.trans (omega_step (by norm_num) (by linarith))
  unfold q
  linarith

theorem single_lower {n : ℕ} (hn : 100 ≤ n) : 0.56 ≤ single n := by
  have h0 : 0 < q n 1 := by unfold q; linarith [omega_one hn]
  have hx : (n : ℝ) ≥ 100 := by exact_mod_cast hn
  have hy : 0 < (n : ℝ) - 1 := by linarith
  have h : 1 + 1/((n:ℝ)-1) ≤ exp (1/((n:ℝ)-1)) := by
    linarith [add_one_le_exp (1/((n:ℝ)-1))]
  have hp := pow_le_pow_left₀ (by positivity) h (n-1)
  rw [← exp_nat_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
    show ((n : ℝ)-1)*(1/((n:ℝ)-1)) = 1 by field_simp] at hp
  have hb : 0 < 1 - 1 / (n:ℝ) := sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  have hi : (1 - 1/(n:ℝ)) * (1 + 1 / ((n:ℝ)-1)) = 1 := by
    have : 0 < (n:ℝ) := by linarith
    field_simp
    ring
  have h2 := mul_le_mul_of_nonneg_left (hp.trans exp_one_lt_d9.le) (pow_pos hb (n-1)).le
  rw [← mul_pow, hi, one_pow] at h2
  exact (le_div_iff₀ h0).mpr (by linarith only [q_one hn, h2])

theorem reciprocal_one {n : ℕ} (hn : 100 ≤ n) : 1 / q n 1 ≤ 1.6 := by
  have h : 0.632 ≤ q n 1 := by unfold q; linarith [omega_one hn]
  exact (div_le_iff₀ (by linarith)).mpr (by linarith)

theorem reciprocal_large {n : ℕ} {m : ℝ} (hm : 2 ≤ m) (hm' : m ≤ n) :
    1 / q n m ≤ 1.2 := by
  have h : 0.864 ≤ q n m := by unfold q; linarith [omega_large hm hm']
  exact (div_le_iff₀ (by linarith)).mpr (by linarith)

/-- The exact truncation and cost formulas discharge all numerical
hypotheses of SmallAction.alternative, leaving only progress bounds. -/
theorem alternative_of_progress {n : ℕ} {m z g₁ g : ℝ}
    (hn : 100 ≤ n) (hm : m = 2 ∨ 3 ≤ m) (hm' : m ≤ n)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (h1 : single n * z ≤ g₁)
    (h2 : m = 2 → g ≤ 2*(2*z-z^2)/q n m)
    (h3 : 3 ≤ m → g ≤ m/q n m) :
    OneMax.SmallAction.alternative m (g₁-1) (g - cost n m) := by
  have hm2 : 2 ≤ m := by rcases hm with h|h <;> linarith
  have hp : 0 < q n m := by unfold q; linarith [omega_large hm2 hm']
  have hl := (mul_le_mul_of_nonneg_right (single_lower hn) hz).trans h1
  refine ⟨g,q n m,omega n 1,hp,omega_one hn,?_⟩
  rcases hm with hm|hm
  · subst m
    refine Or.inl ⟨rfl, ?_, q_two hn,z,hz',by linarith,h2 rfl⟩
    unfold cost
    rw [show (2:ℝ)-1 = 1 by norm_num, show 2-omega n 1-omega n 1 = 2-2*omega n 1 by ring]
  · have hq : q n m ≤ 1 := by
      have hx : (100:ℝ) ≤ n := by exact_mod_cast hn
      exact sub_le_self _ (pow_nonneg (sub_nonneg.mpr ((div_le_one (by linarith)).mpr hm')) _)
    exact Or.inr ⟨hm,hq,by linarith,h3 hm,omega n (m-1),
      omega_large (by linarith) (by linarith), rfl⟩


theorem size_of_scale {n : ℕ} {γ : ℝ} (hg : 0 ≤ γ) (hg1 : γ ≤ 1)
    (scale : 100 ≤ (n : ℝ)*(1-γ)^2) : 100 ≤ n := by
  have hx : (1-γ)^2 ≤ 1 := by nlinarith
  have ht := scale.trans (mul_le_of_le_one_right (Nat.cast_nonneg n) hx)
  exact_mod_cast ht

theorem cost_one {n : ℕ} (hn : 100 ≤ n) : cost n 1 = 1 := by
  have hp : 0 < q n 1 := by unfold q; linarith [omega_one hn]
  unfold cost
  rw [sub_self, show omega n 0 = 1 by simp [omega], one_mul]
  apply (div_eq_iff hp.ne').mpr
  unfold q
  ring

/-- Average the paired-mutation estimate over the shared mutation length.
The expected number of paired ranks containing at least one hit, given
length k, must be supplied from the two independent mutant draws. -/
theorem paired_progress {S : Type} [Fintype S] (law : OneMax.SmallAction.Row S)
    (length gain : S → ℝ) (z : ℝ) (n : ℕ)
    (mean : OneMax.SmallAction.avg law length = 2 / q n 2)
    (pairs : ∀ i, 0 < law.p i → gain i ≤ length i * (2*z-z^2)) :
    OneMax.SmallAction.avg law gain ≤ 2*(2*z-z^2)/q n 2 := by
  have h := OneMax.SmallAction.avg_le law gain (fun i => (2*z-z^2) * length i)
    (fun i hi => by rw [mul_comm]; exact pairs i hi)
  rw [OneMax.SmallAction.avg_scale law (2*z-z^2) length, mean, ← mul_div_assoc,
    mul_comm (2*z-z^2)] at h
  exact h

end OneMax.KernelBounds
