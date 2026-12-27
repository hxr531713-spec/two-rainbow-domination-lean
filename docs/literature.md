# 宽度六的二彩虹支配数 · 文献与原创性核查

检索日期为 2026 年 12 月 26 日。本文用 \(N\ge6\) 表示可变环长，避免与原论文的两个参数混淆。以下区分已发表的结果、由文献直接推出的界，以及本项目需要独立证明的结论。项目自身的核验进度见 [检查点](03_progress_checkpoint.md)。

## 1. 已知界和真实缺口

核心文献为 S. Brezovnik, D. Rupnik Poklukar and J. Žerovnik, *The 2-rainbow domination number of Cartesian product of cycles*, **Ars Mathematica Contemporanea** 25(3) (2025), #P3.04。[期刊 PDF](https://amc-journal.eu/index.php/amc/article/download/3168/2102) · [DOI](https://doi.org/10.26493/1855-3974.3168.74d) · [arXiv v1](https://arxiv.org/abs/2409.18510v1) · [预印本 PDF](https://arxiv.org/pdf/2409.18510)

核对两个版本的 Theorems 1.1、1.2 和第 5 节后，所得基线相同。记 \(g(N)=\gamma_{r2}(C_6\square C_N)\)。

* 交换笛卡尔积的两个因子，在 Theorem 1.1 代入 \((m,n)=(N,6)\)。当 \(N\equiv0\pmod3\) 时，(a) 给出 \(2N\)。当 \(N\equiv2\pmod3\) 时，(c) 给出 \(2N+2\)。其余情形由 (b) 得到
  \[
  6\left((N-1)/3+1/2\right)=2N+1\le g(N)\le6(N+2)/3=2N+4.
  \]
* 在 Theorem 1.2 代入 \((m,n)=(6,N)\)，仅使用第一项上界 \(\lceil 6/3\rceil(N+\beta)\)，亦可直接用 Corollary 4.7。当 \(N\equiv1\pmod6\) 时 \(\beta=1\)，当 \(N\equiv4\pmod6\) 时 \(\beta=2\)。期刊版第 14 页 Table 6 的第 0 行也给出同一组上界。

| \(N\bmod6\) | 已知 \(g(N)-2N\) | 本课题的区分点 |
|---|---:|---|
| 0、3 | 0 | 已有精确公式 |
| 2、5 | 2 | 已有精确公式 |
| 1 | 1 至 2 | 需排除权重 \(2N+1\)。上界 \(2N+2\) 已有 |
| 4 | 1 至 4 | 需给出更强下界和匹配构造 |

对于 \(N=6k+1\)，第一阶段目标上界 \(12k+4\) 由文献直接得到。即使本项目给出了便于逐格核对的构造，也应把主要数学贡献放在下界。更早的 [Stępień, Szymaszkiewicz and Zwierzchowski (2015), Theorem 3](https://link.springer.com/article/10.1007/s10878-013-9658-0) 已经说明，宽度六时达到 \(2N\) 当且仅当 \(3\mid N\)。单独重证这一判别也不构成新分类。

第 5 节讨论固定一个环长后下界与真值之差能否由仅依赖该长度的常数控制，并建议以代数方法研究小宽度、考察图丛。该节没有明确写出本项目的两个余类猜想。宽度六时取常数 4 已由上述界保证，不应将解决一个固定宽度表述为解决一般猜想。

**两个记号问题。** 原文第 3 节开头固定第一坐标的列含 \(n\) 个点，而 Lemma 3.3(a) 证明把列长写作 \(m\)。本项目固定第二坐标，每列恰好 6 点，须从逐点需求重推 \(s_{i-1}+4s_i+s_{i+1}\ge12\)。这个计数思想已有先例。另一个问题是 Theorem 1.2 中第二项上界的 \(\gamma\) 按 \(n\bmod6\) 写出，Proposition 4.8 则按 \(m\bmod6\) 写出。上表的推导完全避开该分支。这些记号差异不影响所用代入。

## 2. 等价表述与容易混淆的参数

### 普通支配

[Brešar, Henning and Rall (2008)](https://doi.org/10.11650/twjm/1500602498) 的等价关系也见核心论文 Theorem 2.1。给定 \(f\)，取
\[
D_f=\{(v,c)\mid c\in f(v)\}\subseteq V(G\square K_2).
\]
某个 \(v\) 的纤维只要选中一点，两点都会被支配。若该纤维空，则两个副本只能各由相邻顶点的同色副本支配。这恰好要求两色都出现。该对应双向可逆，且 \(|D_f|=w(f)\)。因而检索时也须覆盖
\[
g(N)=\gamma(C_6\square C_N\square K_2)
=\gamma((C_6\square P_2)\square C_N).
\]
其中 \(C_6\square P_2\) 是六棱柱图。普通支配数 \(\gamma(C_6\square C_N)\) 少了一个因子，不能据其已知公式断言本问题已经解决。核心论文第 2 节列出的 El-Zahar 和 Shaheen (2007) 属于两因子的普通支配问题。

还有一条仅在 \(N\) 为偶数时直接适用的关联。由 [Azarija, Henning and Klavžar, (Total) Domination in Prisms](https://arxiv.org/abs/1606.08143)，二分图 \(H\) 满足 \(\gamma_t(H\square K_2)=2\gamma(H)\)。取 \(H=C_6\square C_N\square K_2\) 并用 \(K_2\square K_2\cong C_4\)，得 \(2g(N)=\gamma_t(C_6\square C_N\square C_4)\)。检索三维环面全支配时未发现给出本余类答案的公式。

### 普通二支配、意大利支配和二彩虹支配

| 参数 | 每个空点的要求 | 可否在同点放两个单位 |
|---|---|---|
| 二支配 \(\gamma_2\) | 至少两个不同的已选邻居 | 否 |
| 意大利支配 \(\gamma_I\)，又称 weak \(\{2\}\)-domination 或 Roman \(\{2\}\)-domination | 邻居标号之和至少为 2 | 可以，标号取 0、1、2 |
| 二彩虹支配 \(\gamma_{r2}\) | 邻居颜色并集含两色 | 可以，同点有两种不同颜色 |

把已选集改为 0/1 标号，或把颜色集合改为其大小，分别得到
\(\gamma_I\le\gamma_2\) 和 \(\gamma_I\le\gamma_{r2}\)。这两式不提供从 \(\gamma_2\) 到 \(\gamma_{r2}\) 的通用下界。例如在有三个叶子的星图上，给中心两种颜色权重仅为 2，二支配却必须选所有三个叶子。反向也有例子。\(C_6\) 隔点选三个顶点就能二支配。若二彩虹权重至多 3，空点至少三个，至少需要六个邻居颜色贡献，所有已用颜色又至多给六次贡献。故必须是三个不相邻的单色点，且这三个点在绕环次序下每相邻一对都异色，两色无法满足。

**最接近的先例。** R. Shaheen, *On the 2-domination number of Cartesian product of two cycles*, **Advances and Applications in Discrete Mathematics** 12(1) (2013), 83–108。[期刊记录](https://www.pphmj.com/abstract/7631.htm) · [作者公开全文](https://www.researchgate.net/publication/267184321_On_the_2-domination_number_of_Cartesian_product_of_two_cycles)。该文 Theorem 3.6（第 99–100 页）写明 \(N\ge6\) 时，\(\gamma_2(C_6\square C_N)\) 在 \(3\mid N\) 时为 \(2N\)，其余为 \(2N+2\)。第 98–100 页的 Propositions 3.3、3.4 与后续论证涉及列权、一个重列和正常列的移位规律。论文应引用这项工作，不能把此类分列思路整体归为本项目首创。它的可行域只允许 0/1，无法直接排除同点两单位，也没有证明一般二支配集存在相应的双色标记。该文结论仅作相关工作比对，本项目无须假定其证明无误。

**较弱模型的已有边界。**

* [Li, Shao and Xu (2018)](https://doi.org/10.1007/s10878-017-0157-6) 的早期弱二支配结果涉及宽 3、4 和宽 5 下界。可参看 [2024 年 Roman \(\{2\}\)-domination 综述](https://www.mdpi.com/2227-7390/12/17/2771) Theorems 10、11 及随后的说明。
* [Gao, Wang, Liu and Yang (2020)](https://www.mdpi.com/2227-7390/8/4/465) 的 Lemma 1、Theorems 3、4 给出宽 6 的意大利支配数在 \(3\mid N\) 时为 \(2N\)，其余情形的可用界为 \(2N\le\gamma_I\le 2N+2\)。上界取 Lemma 1 的 \(m=6\)，比 Theorem 4 的汇总上界更合适。第 4 节末讨论哪些图族满足 \(\gamma_I=\gamma_{r2}\)。核查其后续文献时尚未找到覆盖宽 6 所有非零模三余类的 \(\gamma_I\ge2N+2\) 定理。
* 文献的明示界与可直接推广的计数应分开。这里补充一个可复核的推算。设 \(N=3k+\ell\)，\(\ell=1,2\)，取沿长环的六行，令行权为 \(q_j\)，置 \(a_j=q_j-k\)。按 Lemma 3.3(a) 的计数，意大利标号也有 \(a_{j-1}+4a_j+a_{j+1}\ge2\ell\)。若有 \(t\) 个非正项，其绝对值共 \(D\)，正项和为 \(P\)，在非正项位置累加得 \(2P\ge2\ell t+4D\)。\(\ell=1\) 时由 \(P\ge6-t\) 得 \(P-D\ge\max(t+D,6-t-D)\ge3\)，即总权至少 \(2N+1\)。\(\ell=2\) 时，每个非正项位置有 \((a_{j-1}-1)_++(a_{j+1}-1)_+\ge 2-4a_j\)，其中 \(x_+=\max(x,0)\)。于是 \(2(P-(6-t))\ge2t+4D\)，从而 \(P-D\ge6\)，即总权至少 \(2N+2\)。因此对 \(N\equiv2\pmod3\)，意大利参数的精确值只需推广现有计数即可得到。真正需要加强的是 \(N\equiv1\pmod3\) 的下界。以上是纸笔推算，不是对其他论文已逐字陈述该推广的主张。

若建立的下界只用非负整数 \(u(v)\) 满足 \(2u(v)+\sum_{z\sim v}u(z)\ge2\)，其论证同时适用于意大利支配。和 Gao 等的上界组合即可确定 \(\gamma_I\)。若同一余类还有匹配的二彩虹构造，即可回答该图族上两数是否相等。这里是对可推广范围的条件性说明，正式结论须核对证明文件的量化范围。

## 3. 后续论文、引文与检索边界

以标题、DOI 和 arXiv 编号反查，并查询 [OpenAlex W4403486945 的引用列表](https://api.openalex.org/works?filter=cites:W4403486945&per_page=100&select=title,doi,publication_year)、[Semantic Scholar](https://www.semanticscholar.org/paper/a74266acda27bd2f0ddf6cd81d410cedd4867483) 和 [OpenCitations](https://api.opencitations.net/index/v2/citations/doi:10.26493/1855-3974.3168.74d)。读取时 OpenAlex 返回 5 条记录，其中两条同名。另两个索引均返回下列前两项。索引更新不同步，引用条数不表示后续成果总数。

1. [Brezovnik, Rupnik Poklukar and Žerovnik, *The 2-rainbow domination number of Cartesian bundles over cycles*](https://link.springer.com/article/10.1007/s10100-024-00949-6)，2024 年在线，2025 年卷期。Theorem 1 取恒等移位 \(\ell=0,m=6\)，对 \(N\equiv1,4\pmod6\) 分别得到上界 \(2N+2,2N+4\)，下界均为 \(2N\)。Theorem 2 研究反射接缝。
2. [*On 2-domination and 2-rainbow domination of cylindrical graphs*](https://link.springer.com/article/10.1007/s40314-025-03201-2)，2025。主要对象 \(P_m\square C_n\) 有开边界。补边闭合后支配数可下降，圆柱下界不能原样搬到环面。
3. [*On 4-domination and 4-rainbow domination of cylindrical graphs*](https://doi.org/10.22049/cco.2025.30780.2616)，2026。颜色数和边界均不同。
4. [Fujita and Smarandache, *Fuzzy, Neutrosophic, and Uncertain Graph Theory*](https://arxiv.org/abs/2605.23936) 与 [同名 Zenodo 记录](https://doi.org/10.5281/zenodo.19411848)，2026。按题名、摘要筛查，主题为不确定图综述，未据此排除整书中一切可能的相关表述。

另查 [Stępień 等的被引列表](https://api.openalex.org/works?filter=cites:W2028406846&per_page=100&select=title,doi,publication_year)、[宽度 4 和 8 论文的被引列表](https://api.openalex.org/works?filter=cites:W2911597308&per_page=100&select=title,doi,publication_year)、[弱二支配](https://api.openalex.org/works?filter=cites:W2734720563&per_page=100&select=title,doi,publication_year)及[意大利支配](https://api.openalex.org/works?filter=cites:W3013373830&per_page=100&select=title,doi,publication_year)的被引列表。排查时注意 [Lange 的 2026 年预印本](https://arxiv.org/abs/2610.06906) 所用 rainbow \(k\)-domination 仅准单色或空集，而[有向环意大利支配](https://arxiv.org/abs/2011.01078) 改变了邻域。

可复查的关键词包括 *2-rainbow domination Cartesian product of cycles C6*, *toroidal grids*, *ordinary domination prism torus K2*, *hexagonal prism Cartesian product cycle*, *total domination product of three cycles*, *Italian domination*, *weak {2}-domination*, *Roman {2}-domination*, *2-domination toroidal grids*，以及中文“圈图 笛卡尔积 二彩虹支配数”。英文网页、arXiv 全文检索和上述公开引文索引均未定位到可直接引用的宽 6 两个余类完整二彩虹公式。中文网页检索的匹配度有限，未穷尽付费索引、学位论文、尚未收录的预印本和其他语言资料。

**可用于投稿的审慎措辞**

> For \(n\equiv1\pmod6\), the bounds of Brezovnik, Rupnik Poklukar and Žerovnik leave a gap of one. For \(n\equiv4\pmod6\), the gap is three. Shaheen determined the ordinary 2-domination number of these tori under the requirement of two distinct selected neighbours. This condition differs from the rainbow requirement, which allows a single neighbour carrying both colours. Gao, Wang, Liu and Yang obtained an upper bound of \(2n+2\) for the Italian domination number when \(3\nmid n\).

这些文献给出了清楚的比较基准。不能以检索未命中作为世界首创的证明。
