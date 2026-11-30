---
bibkey: hooshmand2026infinitesubfactors
authors: Mohammad Hadi Hooshmand
year: 2026
title: Subindices and subfactors of infinite groups and numbers
doi: 10.48550/arXiv.2604.08724
url: https://arxiv.org/abs/2604.08724v1
claim: Problem 2.14(b) asks whether one subset of an infinite group can admit both finite and infinite maximal right subfactor algorithm runs. Section 1.4(g1) asks whether exhaustive iterated left differences with finite stabilization force at least one right subindex to be finite. Section 1.4(g2) asks whether exhaustive left differences in a countably infinite group give right index ℵ₀ exactly when the left difference length is infinite. Question 3.32 asks whether every cardinal from one through ℵ₀ is the stable subindex of an unbounded uncountable real subset containing an interval. Problem 2.14(c) asks for the full positive finite RSFA number spectrum, with or without the infinite number.
strata_touched:
  - D5/S3/Arith/Additive/HooshmandProblem214b
  - D5/S3/Arith/Additive/HooshmandG1Refutation
  - D5/S3/Arith/Additive/HooshmandG2Forward
  - D5/S3/Arith/Additive/HooshmandQuestion332
  - D5/S3/Arith/Additive/HooshmandProblem214c
license: citation-only
triage: anchor
---

# Mixed lengths in the right subfactor algorithm

## Verified locator

Versioned source: https://arxiv.org/abs/2604.08724v1

Full paper: https://arxiv.org/pdf/2604.08724v1

- [§2.2 The RSFA algorithm for infinite groups / §2.2 无限群的右子因子算法](https://arxiv.org/html/2604.08724v1#S2.SS2)
- [Problem 2.14(b) / 问题 2.14(b)](https://arxiv.org/html/2604.08724v1#S2.I8.i2)
- [Problem 2.14(c) / 问题 2.14(c)](https://arxiv.org/html/2604.08724v1#S2.I8.i3)
- [Proposition 2.3 on prescribed forbidden differences / 命题 2.3 给定禁差集](https://arxiv.org/html/2604.08724v1#S2.Thmdefinition3)
- [Lemma 2.9 on maximal runs and right subfactors / 引理 2.9 极大运行与右子因子](https://arxiv.org/html/2604.08724v1#S2.Thmdefinition9)
- [Theorem 2.12 on direct products and maximal runs / 定理 2.12 直积与极大运行](https://arxiv.org/html/2604.08724v1#S2.Thmdefinition12)
- [§1.4(g1) Finite left difference length and right subindices / §1.4(g1) 有限左差长度与右子指标](https://arxiv.org/html/2604.08724v1#S1.SS4.p2)
- [§1.4(g), including the full (g2) clause / §1.4(g) 含完整 (g2) 子句](https://arxiv.org/html/2604.08724v1#S1.SS4.p2.1)
- [§1, least consecutive-equality index / §1 最小相邻相等指标](https://arxiv.org/html/2604.08724v1#S1.p3.5)
- [§1.2, right upper and lower subindices / §1.2 右上与右下子指标](https://arxiv.org/html/2604.08724v1#S1.Ex12)
- [§1.2, common value defining the right index / §1.2 定义右指标的共同值](https://arxiv.org/html/2604.08724v1#S1.I2.i1.p1.1)

DOI: https://doi.org/10.48550/arXiv.2604.08724

The paper credits M. H. Hooshmand. The arXiv v1 metadata lists Mohammad Hadi
Hooshmand.

- [Question 3.32 / 问题 3.32, p. 25](https://arxiv.org/pdf/2604.08724v1#page=25)

## Right subfactor algorithm

Section 2.2 defines the right subfactor algorithm (RSFA). Fix a nonempty subset
\(A\) of a group \(G\). The first choice \(g_0\) is arbitrary. Each later
choice avoids every earlier right translate \((A^{-1}A)g_i\). A finite run
stops at the least index \(N\) for which these translates cover \(G\), so it
makes \(N+1\) choices. An infinite run is maximal if the union of all its
translates covers \(G\).

Lemma 2.9 identifies the countable right subfactors with the images of
maximal runs. Theorem 2.12(a–b) identifies the valid finite prefixes with
direct products by \(A\) and relates the cover criterion to right-subfactor
maximality. Problem 2.14(b) asks for both finite and infinite behavior for a
single subset, including the case where the infinite run is maximal.

Problem 2.14(c) asks whether the RSFA numbers can be exactly the positive
integers, with the alternative spectrum also containing the infinite number
\(\aleph_0\). Proposition 2.3 realizes the complement of an inverse-closed
forbidden set omitting the identity under the strict size bound
\(|F|<|G|\). A separate integer coordinate allows a pair-placement argument
when all forbidden differences have last coordinate zero, including the
case in which the forbidden set and group are both countably infinite.

## Finite left difference length and right subindices

The definitions in Sections 1 and 1.2 use left differences
\(D^0(A)=A\) and \(D^{n+1}(A)=D^n(A)^{-1}D^n(A)\).
The union ranges over positive indices. Left difference length is finite
exactly when there is a least nonnegative index with two equal consecutive
iterates. Exhaustiveness implies that \(A\) is nonempty, since all iterates of
the empty set are empty and a group contains its identity. For a nonempty
subset, the right upper and lower subindices are the supremum and infimum
of the cardinalities of inclusion-maximal subsets \(B\) for which
multiplication on the ordered product \(A\times B\) is injective.

In the additive rational plane take \(A=\{(t,t^2):t\in\mathbb Q\}\).
The first left difference set consists of the points whose first coordinate
is nonzero and the origin. The translated-square criterion used in
Problem 2.14(b) supplies all second coordinates at nonzero displacement
\(d\), since \((t+d)^2-t^2=2dt+d^2\). At zero displacement the only
attainable second coordinate is zero. The second difference set is the
whole plane. For each \((d,e)\), choose \(r\in\{1,2\}\) with
\(d+r\ne0\), and subtract \((r,0)\) from \((d+r,e)\).
The points \((1,0)\) and \((0,1)\) distinguish the first two successor
stages from their respective predecessors. All subsequent iterates are
the whole plane, so the least stabilization index is two.

The collision criterion (1) identifies the right subfactors as the full
vertical fibers. Directness forces any two members of a right
subset to have identical first coordinates, and every subset of a vertical
fiber is direct. The empty set extends to a nonempty fiber, and every
nonempty direct subset extends to its entire fiber. Every full fiber
is maximal and in bijection with \(\mathbb Q\).
The cardinal spectrum is consequently the nonempty singleton
\(\{\aleph_0\}\), with both supremum and infimum equal to \(\aleph_0\).
This refutes (g1).

## 有限左差长度与右子指标

第 1 节和第 1.2 节定义左差迭代 \(D^0(A)=A\) 和
\(D^{n+1}(A)=D^n(A)^{-1}D^n(A)\)，左差并集取遍正指标。左差长度有限
当且仅当存在使相邻两次迭代相等的最小非负指标。若左差并集等于整个群，
则 \(A\) 非空，因为空集的所有迭代均为空，而群含有单位元。对非空子集，
右上子指标和右下子指标分别取所有右子因子基数的上确界和下确界。
右子因子是使有序乘积 \(A\times B\) 上的乘法映射为单射的包含极大子集 \(B\)。

在有理数加法平面中取 \(A=\{(t,t^2):t\in\mathbb Q\}\)。第一次左差得到
所有第一坐标非零的点及原点。问题 2.14(b) 使用的平方差判据表明，
当位移 \(d\ne0\) 时，\((t+d)^2-t^2=2dt+d^2\) 可取任意有理值。
当 \(d=0\) 时，唯一可取的值为零。对任意 \((d,e)\)，从 \(1,2\) 中选取
满足 \(d+r\ne0\) 的 \(r\)，则 \((d+r,e)-(r,0)=(d,e)\)，故第二次左差
得到整个平面。点 \((1,0)\) 属于第一次迭代而不属于原抛物线，点
\((0,1)\) 属于第二次迭代而不属于第一次迭代。后续各次迭代均为整个平面，
所以最小稳定指标为二。

由式 (1) 的碰撞判据，满足单射条件的 \(B\) 中任意两点的第一坐标相同，
且每条竖直纤维的任意子集均满足该条件。空集可扩张为非空纤维，非空的
\(B\) 可扩张为它所在的整条纤维。每条完整的竖直纤维都是极大的，且与
\(\mathbb Q\) 双射。因此右子因子的基数集合恰为非空单点集
\(\{\aleph_0\}\)，其上确界和下确界均为 \(\aleph_0\)。这给出 (g1) 的反例。
