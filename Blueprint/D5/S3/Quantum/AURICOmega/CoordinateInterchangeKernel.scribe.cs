using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class CoordinateInterchangeKernelDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which overlap and order-discrepancy pairs occur at a given cyclic modulus?",
        H("Fixed coordinate-interchange group for order discrepancy"),
        Blocks(
            Paragraph(Text("The full-group reading problem asks how large the order discrepancy J can be " +
                "when the overlap t is fixed. For probes g and h, write t = K(1,g), " +
                "d = K(1,h) − K(g,h), and J = 1 − K(gh,hg). The transported points gh and hg " +
                "belong to the same group with the same kernel. A relation gⁿ = 1 lets us realize " +
                "the pair (t,J) on a fixed coordinate-interchange carrier at zero contrast.")),
            Describe.Lean(DescribeId.Create("cyclic-coordinate-interchange"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/CoordinateInterchangeKernel.fixed_cyclic_reduction"),
                H("Transfer to a fixed cyclic coordinate-interchange group"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let G be any group and K a real kernel on G, normalized on the " +
                        "diagonal, entrywise nonnegative, symmetric, invariant under both left and " +
                        "right translations, and positive semidefinite on every finite indexed list " +
                        "with real coefficients. Suppose g raised to n equals the identity. " +
                        "On the semidirect product W_n of two copies of the additive group ZMod n " +
                        "by the cyclic group of order two acting by coordinate interchange, there is " +
                        "a kernel L satisfying all the same hypotheses. With probes the first " +
                        "coordinate generator and the interchange, L has overlap t, contrast zero, " +
                        "and discrepancy J. If all entries of K are rational, so are those of L. " +
                        "Taking n = 0 uses ZMod 0, the integers, and imposes no restriction on g.")),
                    Paragraph(Text("Put f(x) = K(1,x) and q = h⁻¹gh. Left invariance reconstructs " +
                        "the kernel as f(x⁻¹y). Right invariance makes f central, and symmetry makes " +
                        "f invariant under inversion. Define P(i,j) = f(g^i q^j). Moving q^(-b) " +
                        "cyclically through the reading gives K(g^a q^b, g^c q^e) = P(c−a,e−b). " +
                        "Thus P has a positive semidefinite difference kernel, including lists with " +
                        "repeated points. The powers descend to residues when g^n = 1.")),
                    Paragraph(Text("Set H(i,j) = (P(i,j) + P(j,i))/2. The Gram form of H is the " +
                        "mean of the Gram forms before and after coordinate interchange. Extend H " +
                        "by zero on elements with odd parity and call the profile F. Inversion " +
                        "preserves F because H is even. Conjugation on the even base acts by the " +
                        "identity or coordinate interchange, and conjugation preserves parity, " +
                        "so F is central. The kernel L(x,y) = F(x⁻¹y) is therefore symmetric and " +
                        "bi-invariant. It is normalized and nonnegative, and its Gram form splits " +
                        "into the two parity blocks, each with the difference kernel of H.")),
                    Paragraph(Text(
                        "Both odd probe arguments h' and g'⁻¹h' have zero reading. " +
                        "The first coordinate generator has reading t because P(1,0) and P(0,1) " +
                        "are equal by centrality. The signed mixed moment " +
                        "P(−1,1) is K(g,q) = K(hg,gh) = 1−J. Its inversion P(1,−1) has the same " +
                        "value, so interchange averaging preserves the comparison between g'h' " +
                        "and h'g'. Every target entry is an average of two source entries or zero.")),
                    Paragraph(Text("For example, in the symmetric group on four points let g be the " +
                        "cycle (0 1 2), h the transposition (2 3), and let K(x,y) be the fraction " +
                        "of points on which x and y agree. The input readings are t = 1/4, " +
                        "d = 1/2, and J = 3/4. The signed lattice moment P(−1,1) is 1/4 " +
                        "while P(1,1) is zero. The transported kernel on W_3 has t = 1/4 " +
                        "and J = 3/4, with both odd probe readings zero. This realizes the " +
                        "same nonzero order discrepancy at zero contrast."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cyclic-attainable-projections"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/CoordinateInterchangeKernel.attainable_cyclic_tfae"),
                H("Exact cyclic projections at zero contrast"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix a modulus n and a source universe. Under the same kernel " +
                        "hypotheses, three conditions on a real pair (t,J) are equivalent. It is " +
                        "realized by a source with gⁿ = 1, it is realized by a source with " +
                        "orderOf g = n, and it is realized on W_n at zero contrast with the " +
                        "first-coordinate unit step and the interchange as probes. Exact order " +
                        "implies the power condition. The cyclic transfer gives the forward " +
                        "direction with rational target entries whenever the source entries are " +
                        "rational.")),
                    Paragraph(Text("For the reverse direction use the given kernel on W_n with " +
                        "its prescribed probes. The unit step of ZMod n has additive order n. " +
                        "The first-coordinate inclusion and the base inclusion into the " +
                        "semidirect product are injective homomorphisms, so the first probe has " +
                        "the same order. To obtain a source in any universe, lift W_n and pull " +
                        "the kernel back along the projection. This projection is a group " +
                        "isomorphism and preserves the probe orders and readings. Each lifted " +
                        "Gram test is the original test on the list of projected points. At " +
                        "positive n the carrier has n² base points and two parities, so the " +
                        "reverse witness has 2n² points. At n = 1 its first probe is the " +
                        "identity and normalization forces (t,J) = (1,0). At n = 0 the power " +
                        "condition is automatic, the base is the integer lattice, and orderOf = 0 " +
                        "denotes infinite order. The Lean equivalence checks the exact-order " +
                        "reverse for real kernels. The forward rationality clause is checked " +
                        "in the cyclic transfer theorem."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("attainable-projection"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/CoordinateInterchangeKernel.attainable_iff_fixed"),
                H("Exact attainable projection at zero contrast"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For groups in Type, a real pair (t,J) is attainable with the " +
                        "stated kernel hypotheses if and only if it is attainable on the fixed " +
                        "integer coordinate-interchange group W = W_0 with the prescribed two probes " +
                        "and d = 0. The forward direction uses the cyclic transfer with n = 0. " +
                        "The reverse direction takes W itself as the source group. Consequently " +
                        "at any attainable pair the minimum of the absolute contrast is zero. " +
                        "The transfer from an individual source group is universe-polymorphic.")),
                    Paragraph(Text("Strict separation imposes an additional property. If t = 1, " +
                        "the first coordinate generator has reading one against the identity. " +
                        "If J = 0, the elements g'h' and h'g' have reading one against each other. " +
                        "These elements are distinct on W, so neither boundary admits a strictly " +
                        "separating kernel on W with these probes. A null subgroup quotient can " +
                        "change the carrier. Interior separation, Fourier representation, density " +
                        "of rational or finite realizations, and the numerical upper envelope of J " +
                        "are separate mathematical questions."))),
                DescribeRole.Theorem),
            new DocumentBlock.Section(H("Book application for Chapter 25, §25.1.4"),
                Blocks(
                    Paragraph(Text("中文。以 t = K(1,g) 记录重叠，以 J = 1 − K(gh,hg) 记录换序差异。" +
                        "设群核为实值、逐项非负、对称且左右平移不变，对角线为 1，任意有限点列的格拉姆矩阵均半正定。" +
                        "若 gⁿ = 1，可在 W_n 中重现同一对读数。W_n 由两条模 n 的坐标轴与交换两轴的操作组成，" +
                        "固定探针为第一轴走一步和交换两轴，探针对比度为零。构造读取 gⁱ(h⁻¹gh)ʲ，" +
                        "平均交换坐标前后的读数，并把奇陪集的读数置零，因此有理核仍取有理值。" +
                        "当 n > 0 时，反向用有限载体上的第一轴探针实现恰好 n 阶。当 n = 0 时，两轴取整数，" +
                        "幂条件自动成立，第一轴探针为无限阶。")),
                    Paragraph(Text("English. Record the overlap t = K(1,g) and the order discrepancy " +
                        "J = 1 − K(gh,hg). Assume a real, entrywise nonnegative, symmetric, " +
                        "bi-invariant kernel with diagonal entries one and positive semidefinite " +
                        "Gram matrices on every finite list. If gⁿ = 1, the same pair occurs on W_n, " +
                        "which has two axes modulo n and an interchange of the axes. The fixed " +
                        "probes are a unit step on the first axis and the interchange. Their " +
                        "contrast is zero. Read gⁱ(h⁻¹gh)ʲ, average the two coordinate orders, " +
                        "and assign zero to the odd coset. This preserves rational entries. " +
                        "For n > 0, the first-axis probe gives an exact-order-n reverse witness " +
                        "on the finite carrier. At n = 0, the axes are integer lattices, the power " +
                        "condition is automatic, and the first-axis probe has infinite order.")),
                    Paragraph(Text(
                        "[Original question](https://github.com/the-omega-institute/trureturing/issues/35300#issuecomment-7244661419) · " +
                        "[Public derivation](https://github.com/the-omega-institute/trureturing/issues/35300#issuecomment-7244916849) · " +
                        "[Cyclic projection amendment](https://github.com/the-omega-institute/trureturing/issues/35300#issuecomment-7247712993) · " +
                        "[Bilingual book proposal](https://github.com/the-omega-institute/trureturing-books/issues/1952#issuecomment-7244981510)"))))),
        []));
}
