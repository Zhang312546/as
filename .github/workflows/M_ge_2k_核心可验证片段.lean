/-
  M(k) ≥ 2k：纯 Lean 4 核心可验证片段（零 import，无需 Mathlib）
  ============================================================
  本文件只含**完整证明、无 sorry** 的组合/算术/逻辑胶水部分。
  验证方式：安装 Lean 4 后直接 `lean M_ge_2k_核心可验证片段.lean`，
  无输出即全部通过（无需 lake / Mathlib）。
  ⚠️ 当前环境未安装 Lean（GitHub 限速无法下载工具链），
     以下证明为逐项手工核验，尚未经机器检查——如实标注。
  深层几何/拓扑部分见配套蓝图 M_ge_2k_Lean蓝图.lean。
-/

/-! ## 1. 计数恒等式：4 + 2(k−2) = 2k（主定理的计数胶水） -/

theorem count_2k (k : Nat) (hk : 2 ≤ k) : 4 + 2 * (k - 2) = 2 * k := by
  omega

/-! ## 2. j=1 引理的算术核心：
    纯 9 等分中某线小侧 1 块 ⇒ 大侧 8 块由其余 3 线切出；
    但 3 线在凸体上至多 7 块（懒侍者界 R(3)=7，几何部分在蓝图中）。
    此处形式化其矛盾推导。 -/

theorem j1_impossible (n : Nat) (h3lines : n ≤ 7) (hsplit : 1 + n = 9) : False := by
  omega

/-- 一般形式：k 线纯 n 等分中，某线小侧 j 块 ⇒ 大侧 n−j 块由 k−1 线切出，
    受懒侍者界 R(k−1) 约束。j 的可行域由该界排除。 -/
theorem j_feasible (n j rest R : Nat)
    (hcount : j + rest = n) (hbound : rest ≤ R) : j ≥ n - R := by
  omega

/-! ## 3. 抽象归约胶水：构造 ⇒ 2k（主定理的逻辑骨架，完全可证）

    把"几何构造存在性"抽象为假设 `construction`，
    主定理从它到 2k 的归约在此完整证明——
    这正是蓝图里 M_ge_2k 的证明结构，剥离几何后机器可查。 -/

variable {Body Config : Type}
variable (Pieces : Body → Config → Nat → Prop)
-- Pieces K C n ：配置 C 把物体 K 切出 n 块等积（公共面积>0，允许零头）

theorem M_ge_2k_glue (K : Body) (k : Nat) (hk : 2 ≤ k)
    (construction : ∃ C : Config, Pieces K C (4 + 2 * (k - 2))) :
    ∃ C : Config, Pieces K C (2 * k) := by
  obtain ⟨C, hC⟩ := construction
  refine ⟨C, ?_⟩
  rw [← count_2k k hk]
  exact hC

/-! ## 4. 块数上界胶水：11 等分不可能 ⇒ M(4) ≤ 10 的逻辑骨架 -/

theorem upper_bound_glue (K : Body)
    (no11 : ∀ C : Config, ¬ Pieces K C 11)
    (mono : ∀ C : Config, ∀ n m : Nat, n ≤ m → Pieces K C m → Pieces K C n) :
    ∀ C : Config, ¬ Pieces K C 12 := by
  intro C hC
  exact no11 C (mono C 11 12 (by omega) hC)

/-! ## 验证清单（手工核验记录）
  count_2k       : k≥2 时 Nat 减法正常，4+2k−4=2k；omega 线性算术 ✓
  j1_impossible  : 1+n=9 ⇒ n=8 与 n≤7 矛盾；omega ✓
  j_feasible     : j = n−rest ≥ n−R；omega ✓
  M_ge_2k_glue   : obtain 提取构造，rw ← count_2k 把目标 2k 改写为 4+2(k−2)，exact ✓
  upper_bound_glue: 12 块 ⇒(单调性) 11 块 ⇒ no11 矛盾 ✓
  全部只用 Lean 核心（omega/rw/obtain/refine/exact/intro），无 Mathlib 依赖。
-/
