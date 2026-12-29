# Benenti 五次系统零纤维的全参数否证

对每组实参数 $a<b<c$、$k>0$，整个实伴随零纤维都不同胚于两条完整单孤子曲线的乘积。[原文第 3 题 C1](https://arxiv.org/pdf/2611.39065v1#page=24) · [数学推导](Proof.md)

[已收录的 PR #3](https://github.com/lean4human/L4H-20261212-021825-6A6C-BenentiQuinticZeroFiberSolitonCurveProduct/pull/3) 用 $(-4,-1,0,1)$ 否证冻结命题。独立附录量化所有容许参数，复用在合入提交 `239d2157476af8b93a089daa0865600a31f4a843` 中已核验的 `BenentiChecks.lean` 与 `BenentiEndSeparation.lean`。它推广了该提交的归一化、满射、紧集原像和异号原像比较。主声明是 [BenentiGeneralTheorem.every_admissible_fiber_disproof](BenentiGeneralTheorem.lean)。[AuditBenentiGeneral.lean](AuditBenentiGeneral.lean) 核验一般结果对冻结命题的特化。

## 复验

从本仓库根目录运行下列命令。现有 `lean/environment` 将依赖固定为 Lean 4.35.0 与 Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`。首次运行可用 `lake exe cache get` 获取 Mathlib 缓存。编译使用信任级别 0，警告视为错误。编译产物保存在临时目录。

~~~sh
appendix_repo_root=$(pwd -P)
appendix_src="$appendix_repo_root/docs/research/benenti-all-parameters"
appendix_modules="$appendix_repo_root/lean/proofs/proposition/Modules"
appendix_objects=$(mktemp -d)
export appendix_repo_root appendix_src appendix_modules appendix_objects

cd "$appendix_repo_root/lean/environment"
lake exe cache get
lake env sh -eu <<'REPLAY'
export LEAN_PATH="$appendix_objects:$LEAN_PATH"
lean -t 0 -DwarningAsError=true -R "$appendix_repo_root/lean/targets/proposition" \
    -o "$appendix_objects/Target.olean" "$appendix_repo_root/lean/targets/proposition/Target.lean"
for module in BenentiChecks BenentiEndSeparation
do
    lean -t 0 -DwarningAsError=true -R "$appendix_modules" \
        -o "$appendix_objects/$module.olean" "$appendix_modules/$module.lean"
done
for module in BenentiGeneralAlgebra BenentiGeneralOverlap BenentiGeneralInverse \
    BenentiGeneralNormalization BenentiGeneralProper BenentiGeneralSurjective \
    BenentiGeneralTheorem AuditBenentiGeneral
do
    lean -t 0 -DwarningAsError=true -R "$appendix_src" \
        -o "$appendix_objects/$module.olean" "$appendix_src/$module.lean"
done
leanchecker -v AuditBenentiGeneral
REPLAY
~~~

公理审计报告 `propext`、`Classical.choice` 和 `Quot.sound`。附录的复验适用于这里的一般定理。题库的原始验收记录对应 PR #3 的固定反例。[冻结目标](../../../lean/targets/proposition/Target.lean) · [原始验收检查](https://github.com/lean4human/L4H-20261212-021825-6A6C-BenentiQuinticZeroFiberSolitonCurveProduct/runs/162546948639)

## 贡献和许可

原问题、系统与比较曲线由 Alexey V. Bolsinov、Andrey Yu. Konyaev 和 Vladimir S. Matveev 提出。本目录的原创证明、推广代码和数学说明由 GitHub 账号 `ElonSG` 公开贡献，采用 CC BY 4.0。附录将原 PR #3 的商代数构造、归一化和紧集论证改写为一般参数。Mathlib 由固定环境引入，适用其原许可。[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) · [Mathlib 许可](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/LICENSE)
