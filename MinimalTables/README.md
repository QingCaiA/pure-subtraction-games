# A sharp five-move bound for inclusion-minimal representations of purely periodic subtraction games with shortest size three

纯周期减法博弈中最短表示恰有三步时，包含极小表示至多五步

In normal-play one-heap subtraction, suppose the full Sprague-Grundy sequence is periodic from heap zero and its shortest move set has size three. Every inclusion-minimal move set giving the same value at every heap has at most five elements, even allowing infinite competitors. The bound is attained for infinitely many distinct least periods. The Lean proof of the general bound assumes the period classification of Manabe (arXiv:2609.05358v3) as an explicit hypothesis. The sharp examples are formalized independently. This addresses Liu’s question (arXiv:2612.40476, p. 4).

OpenAI Codex generated mathematical arguments, Lean code and documentation. Gemini Helium assisted with literature searches and static review of drafts. This software release includes a technical report. It has not undergone human peer review and makes no claim of priority.

QingCaiA · [Previous archive](https://zenodo.org/records/25117381)

## Reading guide

The [classification crosswalk](分类对照.md) separates the external input from the Lean implications and the sharpness proof. For m = 3, the move sets {2, 11, 13} and {2, 6, 11, 12, 17} give the same Grundy sequence of least period 23.

### 五步界与取等族

[Report](数学证明.md) · [Lean](Lean/Answer.lean) · [Verification or companion evidence](验收与复算.md)

From the release directory with Python 3.11 or later run the following finite or archived-evidence checks.

~~~text
python -B -X utf8 check.py 48
~~~

## Scope and reuse

This archive contains the new module or modules of the series. The links above point to the relevant verification instructions and inherited inputs. Archived Lean checks refer to the supplied formal statements and their assumptions. Rechecking the archive does not rerun every Lean build. Where used, LEAN_BIN denotes the selected distribution’s bin directory and LEAN_PACKAGES the directory of prebuilt Lake packages. Paths in the verification guides have been made portable. The original Lean files are unchanged.

Earlier and third-party materials retain their notices. See the associated Zenodo record for licensing.

---

# Liu 三步等价步集问题

**答案为否。最短表恰有三步时，包含极小表至多五步，且五步可以取到。**

最小示范参数 $m=3$ 给出 $S=\{2,11,13\}$ 和 $T=\{2,6,11,12,17\}$，从零逐堆的完整 SG 函数相同，最小周期 23。五步按顺序分别在堆量 2、14、19、13、18 提供该表中唯一的到零走法。原题允许无限表，纯周期截断使每张极小表自动有限。

## 建议阅读顺序

1. [中文数学证明](数学证明.md) 给出全域证明、五步无穷族和明确的文献依赖。
2. [Lean 总入口](Lean/Answer.lean) 的 bestOnRows 证明分类表覆盖域内最优常数恰为 5。answer 以 PublishedPeriods 为显式输入。全域使用 [Manabe v3](https://arxiv.org/abs/2609.05358v3) 的已知分类，该分类未在本包重证。[取等族](Lean/Sharp.lean) 独立于该输入。
3. [验收与复算](验收与复算.md) 有两轮隔离重编、全声明重放、官方检查器、[独立 Python 复算](check.py) 的命令和日志。

4. [证明所用的分类分支](分类对照.md) 和 [文献核对](查新裁决.md)。

本包不含论文全文和外部研究库。查新不构成全球优先权确认。
