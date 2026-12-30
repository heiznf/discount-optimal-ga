import OneMax

/-!
# 论文核验导读

在 VS Code 中打开本工程根文件夹，把光标放到任一 #check 行，
在 Lean Infoview 中读完整命题。按 F12 打开证明。箭头前的参数和
圆括号内的假设必须一起读。详见 README.md。
-/

-- A. 先看完全具体的结论。这些证明不导入 JavaScript 生成的表。
#check OneMax.ExactLast.proposition_one_last
#check OneMax.ExactLast.reversal
#check OneMax.ExactLast.better_sound

-- B. 第 5 节。给定单代成功率和成本，证明唯一阈值及临界处并列。
#check OneMax.Threshold.Grid.finite_threshold
#check OneMax.Threshold.Grid.threshold_of_scalar_limits
#check OneMax.Psi.dyadic_nonconvergence

-- C. 定理 1 的主要依赖。特别注意单代矩、占用权重和末段成本的假设。
#check OneMax.Moments.lemma_one_upper
#check OneMax.Bellman.Model.extra_cost
#check OneMax.Bellman.Model.excess_from_gain
#check OneMax.Drift.expansion_from_occupations
#check OneMax.Average.uniform_average
#check OneMax.Horizon.linear_iff
#check OneMax.Horizon.relative_limit

-- D. 定理 2。先读 Inputs 的字段，再读严格最优性和策略比较。
#print OneMax.SmallAction.Inputs
#check OneMax.SmallAction.strict_optimality
#check OneMax.SmallAction.policy_comparison

-- E. 第 7–8 节及附录 B。最后一个命题仅对归档数字作判断。
#check OneMax.Bellman.eliminateLoop
#check OneMax.Bellman.Model.singleSwitchMean
#check OneMax.Bellman.Model.performance_difference
#check OneMax.Certificate.certify
#check OneMax.Certificate.cost_enclosure
#check OneMax.FiniteData.archivedChecks
