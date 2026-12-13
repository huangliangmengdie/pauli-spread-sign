# 二进维度的泡利测量修正项何时非负

[英文论文](PauliSpreadSign.pdf) · [LaTeX 源码](Manuscript/paper.tex) · [English](README.md) · [Lean 证明索引](Proof/README.md) · [计算核验](Verification/README.md)

**研究预印本 · 2026 年 12 月 13 日 · 尚未同行评审**

在四维，五组互无偏基的七比特下界用到了一个十五平方恒等式。把同一个修正项搬到更多量子比特上，还能保证它非负吗？

设 $q=2^n$，在有限域构造的 $q+1$ 个泡利对易类内，将每条二元直线的三个非平凡期望值记作 $a,b,c$，类内符号满足乘法关系。每条直线只计一次，把

$$3abc-a^2b^2-b^2c^2-c^2a^2$$

对全部直线求和得到 $T$。**对所有纯态都有 $T\ge0$，当且仅当 $n\le2$。**

- 二维时没有这样的直线。四维时 $2T$ 恰好等于十五个实四次多项式的平方和。
- 八维有一个显式纯态使九个类的修正项逐个为负。因此给各类任意非零的非负权重也无法挽救这个论证。
- 对一般维数，先以子域提升处理部分指数，再把阶为 $q-1$ 和 $q+1$ 的两个循环群联系起来。它们的谱分别覆盖绝对迹为零和为一的部分。联合二阶矩与所有谱权重非负的假设矛盾。

[分类定理](Proof/Spread/Threshold.lean)限于这族有限域泡利测量。它排除了沿用该修正项证明高维熵界的一条路线。高维的最小熵仍是另一个问题。若把不同类之间的对易算符对也算进去，会得到[另一个非负恒等式](Proof/Spread/AllPairs.lean)。

## 怎样复核

在项目根目录用 Python 3.11 或更高版本运行第一条命令。它只依赖标准库，校验文件哈希、核对日志并独立重算文中的有限计算。请勿开启 Python 的 `-O` 选项。

~~~bash
python3 Verification/check_all.py
~~~

若要从源码重建证明，安装 Git 和 [elan](https://github.com/leanprover/elan)。Lean 和 Mathlib 均锁定为 v4.36.0，首次获取依赖需联网。每篇论文使用独立目录。

~~~bash
cd Proof
export LEAN_NUM_THREADS=2
lake exe cache get
lake build
lake env lean Audit.lean
bash replay.sh
~~~

可直接查阅[编译日志](Verification/clean_build.log)、[24 个声明的公理依赖](Verification/clean_audit.log)和 [85 个本地模块的内核重放记录](Verification/clean_replay.log)。快速复算与完整的 Lean 验证分开进行。英文主页给出 PDF 的编译命令。

## 引用和许可

引用时请列出 *The sign of the Pauli spread correction in binary dimension*、项目名 `pauli-spread-sign` 和使用的提交号或压缩包校验值。Lean、Python 和构建代码采用 [MIT](LICENSE)，稿件和源文件、原创数据及说明文字在权利允许的范围内采用 [CC BY 4.0](LICENSES/CC-BY-4.0.txt)。第三方文献和依赖沿用各自的许可。

本项目在 OpenAI Codex 协助下完成，涉及文献检索、证明、形式化、计算核验和写作。未指定个人作者或机构，也未主张发现优先权。Lean 能核验精确陈述的定理。物理解读、文献覆盖范围和创新性仍需独立审阅。
