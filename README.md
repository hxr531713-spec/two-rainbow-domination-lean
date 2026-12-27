# Two-rainbow domination on tori of width six

[English paper (PDF)](docs/paper/main.pdf) · [LaTeX source](docs/paper/main.tex) · [中文导读 (PDF)](docs/paper/guide-zh.pdf) · [Lean theorem](FormalProof/Finite.lean) · [Axiom audit](results/axiom-audit.txt)

Assign each vertex of the Cartesian product $C_6 \square C_n$ a subset of $\{1,2\}$. Every vertex with an empty label must see both colours among its four neighbours. The two-rainbow domination number is the smallest possible sum of the label sizes.

For every $n \ge 6$, the exact value is $2n$ plus the excess in this table.

| $n \bmod 6$ | 0 | 1 | 2 | 3 | 4 | 5 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Two-rainbow domination | 0 | 2 | 2 | 0 | 4 | 2 |
| Italian domination and 2-domination | 0 | 2 | 2 | 0 | 2 | 2 |

In particular, for $k \ge 1$, the two-rainbow domination numbers at lengths $6k+1$ and $6k+4$ are $12k+4$ and $12k+12$, respectively. The paper gives a combinatorial proof. The Lean development proves the lower bounds and constructs minimizers. See `R6.torus_classification` for the finite graph and `R6.main_theorem` for the periodic formulation.

### Reproduce the checks

From the repository root, use Python 3.10+ without optimization and elan with the pinned Lean 4.36.0 toolchain.

~~~sh
python scripts/check.py --fresh
~~~

This command runs the Python cross-checks, builds the Lean project, audits the theorem dependencies and replays the proof with Lean's kernel. It updates reports in `results/`. The standard checks need no third-party Python packages or Mathlib. The manuscript is a research draft and has not been peer reviewed. Its preparation note describes the contributions of OpenAI Codex.

## 宽六环面的二彩虹支配数

本项目给出环的笛卡尔积 $C_6 \square C_n$ 在所有 $n \ge 6$ 时的二彩虹支配数。上表列出各支配数相对 $2n$ 的增量。例如 $n=10$ 时，二彩虹支配数是 24，意大利支配数与普通二支配数均为 22。项目还形式化证明了相应的棱柱图普通支配数结论。

- [三页中文导读](docs/paper/guide-zh.pdf) · [英文论文 PDF](docs/paper/main.pdf) · [可编辑 LaTeX，文末含参考文献](docs/paper/main.tex) · [文献和新颖性边界](docs/literature.md)
- [第一阶段组合证明与逐点表](docs/structural-note.md) · [对角线计数](docs/diagonal.md) · [低超额的局部结构](docs/local.md)
- [第一阶段独立搜索](docs/audit_graph.md) · [第二阶段精确实验及完备性](docs/exact-small.md)
- [阶段一反查](docs/reverse-review.md) · [完整分类的独立复查](docs/review-classification.md) · [逐声明记录](docs/03_progress_checkpoint.md)
- [公理与源文件摘要](results/axiom-audit.txt) · [内核重放记录](results/kernel-replay.txt)

## 形式化入口

| 文件 | 要核对的声明 |
|---|---|
| [Basic.lean](FormalProof/Basic.lean) | 两个独立二元指示数表示颜色子集。Legal 为周期标号，Minimum 同时要求下界与可达性。 |
| [Geometry.lean](FormalProof/Geometry.lean) | point_bound、antipodal、strip、weak_lower、phase_one_walk、accounting、telescope、boundary、no_window。名字 optimum 只表示按模 3 计算的无色下界。 |
| [Lemmas.lean](FormalProof/Lemmas.lean) | thin_prefix、budget_window、four_lower 和其余上界构造。 |
| [MainTheorem.lean](FormalProof/MainTheorem.lean) | phase_one、phase_two、main_theorem。 |
| [Finite.lean](FormalProof/Finite.lean) | torus_classification 直接量化 Fin 6 × Fin n 上所有赋值。lift_iff、lift_weight、restrict_lift 给出与周期模型的对应。 |
| [Italian.lean](FormalProof/Italian.lean) | italian_and_two_domination 以取值上限 2 和 1 分别给出两种无色支配数。 |
| [Prism.lean](FormalProof/Prism.lean) | prism_iff、prism_classification 及 n=4 的反例 four_columns_example。 |

正式工程只导入随 Lean 发布的 Std 和本目录模块。没有把其他研究工程、Python、优化器、文件哈希或原生计算结果当作数学前提。构造中的常量由普通 decide 验证，omega 等策略生成的证明项由 Lean 内核检查。重放使用相同内核，不能替代第二套独立实现或同行评审。

## 如何复算

从仓库根目录运行以下命令。需要 elan 和指定版本的 Lean、常规 Python 3.10 或更高版本。不要给 Python 加 -O。标准复核不需要第三方 Python 库。

~~~powershell
lake build
python scripts/check.py --fresh
~~~

复核脚本会重跑事前验证、两套搜索、论文表格与棱柱见证检查、Lean 构建、逐定理公理清单及可选的全依赖重放。结果写在 results/，不能用其中的文件反推证明。不同系统的报告换行可能不同。

- **独立的整数优化对照**可用 python scripts/review.py --milp 重做。需要 SciPy，本次为 1.16.3。结果在 results/milp.json，含可行见证和数值对偶界。该步骤不参与定理证明。
- **探索式搜索**可用 python scripts/search.py 重做。默认从已验证的目标权重找样例。加 --explore 对 n=10 使用早期较弱下界，尝试顺序较慢。此脚本限制候选支撑，不用它的失败判定不可行。完整排除低权值模式见 scripts/exact_small.py。
- **写作**可在本目录运行 tectonic docs/paper/main.tex。英文稿保留匿名作者栏，说明了用户提供的想法和 Codex 协助。尚无外部同行评审或首创性认证。中文导读的源文件为 docs/paper/guide-zh.tex，重新排版需仿宋 FangSong 与黑体 SimHei 或替换为可用中文字体。PDF 本身可直接阅读。
