# R6 · 增量核验

第一阶段验算已运行，记录见 results/phase1.json。每条成功记录均对应一次独立的 lake env lean FormalProof/Lemmas.lean。如声明在别的文件，该文件也需单独编译通过。

**当前入口**　从 README.md 和 FormalProof/Finite.lean 末尾的 torus_classification 读取已核验结果。下列进度按时间顺序追加，旧条目里的待办仅描述当时状态。已导出七页英文稿和三页中文导读，保留 LaTeX。后续如要投稿，先根据目标期刊更新文献并由作者核读定稿。

- Basic · Label ✓
- Basic · Col ✓
- Basic · size ✓
- Basic · mass ✓
- Basic · Sees ✓
- Basic · Triple ✓
- Basic · total ✓
- Basic · weight ✓
- Basic · Legal ✓
- Basic · Minimum ✓
- Lemmas · point_bound ✓
- Lemmas · Rows ✓
- Lemmas · rowsOfTriple ✓
- Lemmas · column_bound ✓
- Lemmas · tight ✓
- Lemmas · pairMass ✓
- Lemmas · pair_bound ✓
- Lemmas · antipodal ✓
- Lemmas · slide ✓
- Lemmas · rotate_sum ✓
- Lemmas · floor_sum ✓
- Lemmas · supply ✓
- Lemmas · supply_sum ✓
- Lemmas · baseline ✓
- Lemmas · no_thin ✓
- Lemmas · normal_run ✓
- no_thin · 移除未使用的改写并重验 ✓

- Lemmas · end_obstruction ✓
- Lemmas · strip ✓
- Lemmas · optimum ✓
- Lemmas · weak_lower ✓
- Lemmas · rainbow_lower ✓
- Lemmas · Walk ✓
- Lemmas · emptyWalk ✓
- Lemmas · put ✓
- Lemmas · total_ext ✓
- Lemmas · closeWalk ✓
- Lemmas · tile ✓
- Lemmas · phase_one_loop ✓
- Lemmas · phase_one_walk ✓
- MainTheorem · phase_one ✓
第一阶段核心构建通过。phase_one 和 weak_lower 仅依赖标准三公理，见 results/phase1-axioms.txt。下一步独立求解 6k+4 并提取周期构造。

第二阶段见 exact-small.md、local.md、diagonal.md。verify_conjecture.py 已验算上界与对角式，待实施 Lean。

- Lemmas · bit ✓
- Lemmas · complement ✓ (续接复验)

- Lemmas · demand ✓
- Lemmas · line ✓
- Lemmas · accounting ✓
- Lemmas · telescope ✓
- Lemmas · Small ✓
- Lemmas · boundary ✓
- Lemmas · forced_bits ✓
- Lemmas · empty_bit ✓
- Lemmas · aligned ✓
- Lemmas · small_relabel ✓
- Lemmas · turn ✓
- Lemmas · turn_mass ✓
- Lemmas · turn_small ✓
- Lemmas · mirror ✓
- Lemmas · mirror_mass ✓
- Lemmas · mirror_small ✓
- Lemmas · Spaced ✓
- Lemmas · spaced ✓
- Lemmas · center_pair ✓
- Lemmas · Light ✓
- Lemmas · side_cost ✓
- Lemmas · reverse_rows ✓
- Lemmas · Window ✓
- Lemmas · partition ✓
- Lemmas · normalized_window ✓
- Lemmas · no_window ✓
- 已逐声明核验至 no_window，原 Lemmas.lean 整体转入 Geometry.lean（SHA256 相同后接入）。后续在 Lemmas.lean 证明存在性。

- Lemmas · Budget ✓
- Lemmas · shifted ✓
- Lemmas · prefix_cap ✓
- Lemmas · short_block ✓
- Lemmas · heavy_window ✓
- Lemmas · find_three ✓
- Lemmas · medium_window ✓
- Lemmas · slack_cap ✓
- Lemmas · positive ✓
- Lemmas · separated ✓
- Lemmas · prefix_ten ✓
- Lemmas · thin_prefix ✓
- Lemmas · thin_window ✓
- Lemmas · budget_window ✓
- Lemmas · four_lower ✓
- Lemmas · block_three ✓
- Lemmas · upper_zero ✓
- Lemmas · upper_two ✓
- Lemmas · block_six ✓
- Lemmas · upper_four ✓
- MainTheorem · phase_two ✓
- MainTheorem · main_theorem ✓
- MainTheorem · main_theorem ✓
分类核心 R6.main_theorem、phase_one、phase_two 已构建，公理记录见 results/classification.txt。后续补有限图接口和独立复核。

- Finite · Assignment ✓
- Finite · idx ✓
- Finite · covered ✓
- Finite · Dominates ✓
- Finite · finiteWeight ✓
- Finite · liftGrid ✓
- Finite · cover_iff ✓
- Finite · triple_iff ✓
- Finite · idx_shift ✓
- Finite · idx_cycle ✓
- Finite · lift_iff ✓
- Finite · lift_weight ✓
- Finite · restrict_lift ✓
- Finite · finite_minimum ✓
- Finite · torus_classification ✓
- Italian · BinaryTriple ✓
- Italian · BinaryWalk ✓
- Italian · emptyBinaryWalk ✓
- Italian · putBinary ✓
- Italian · closeBinaryWalk ✓
- Italian · binary_block ✓
- Italian · binary_words ✓
- Italian · Counts ✓
- Italian · CountCover ✓
- Italian · countWeight ✓
- Italian · count_eq ✓
- Italian · rows_iff ✓
- Italian · tag ✓
- Italian · tag_size ✓
- Italian · count_lower ✓
- Italian · binary_solution ✓
- Italian · italian_and_two_domination ✓
- Prism · Selection ✓
- Prism · layers ✓
- Prism · prismDom ✓
- Prism · prism_iff ✓
- Prism · prism_classification ✓
- Prism · four_columns_example ✓
## 2026-12-27 · 分类与扩展定理

七个 FormalProof 模块、根入口已构建。Phase 1 和 Phase 2、所有 n≥6 的完整分类、有限图接口、意大利及普通二支配、棱柱等价、n=4 反例均已通过。88 条 theorem 声明通过公理清单，未引入额外公理。lake env leanchecker --fresh --verbose FormalProof 已退出 0。英文稿与源文件见 docs/paper/。论文尚未外审，文献排查范围见 literature.md。
