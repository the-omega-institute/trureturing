using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class CoordinateInterchangeKernelDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which overlap and order-discrepancy pairs require a different group?",
        H("Fixed coordinate-interchange group for order discrepancy"),
        Blocks(
            Paragraph(Text("The full-group reading problem asks how large the order discrepancy J can be " +
                "when the overlap t is fixed. For probes g and h, write t = K(1,g), " +
                "d = K(1,h) − K(g,h), and J = 1 − K(gh,hg). The transported points gh and hg " +
                "belong to the same group with the same kernel. The whole-group optimization of J " +
                "has an exact reduction to a single group with two prescribed probes.")),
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
                        "The order of the first coordinate generator is n for positive n. " +
                        "Taking n = 0 uses ZMod 0, the integers, and imposes no restriction on g.")),
                    Paragraph(Text("Put f(x) = K(1,x) and q = h⁻¹gh. Left invariance reconstructs " +
                        "the kernel as f(x⁻¹y). Right invariance makes f central, and symmetry makes " +
                        "f invariant under inversion. Define P(i,j) = f(g^i q^j). Moving q^(-b) " +
                        "cyclically through the reading gives K(g^a q^b, g^c q^e) = P(c−a,e−b). " +
                        "Thus P has a positive semidefinite difference kernel, including lists with " +
                        "repeated points. The powers descend to residues when g^n = 1.")),
                    Paragraph(Text("Set H(i,j) = (P(i,j) + P(j,i))/2. The Gram form of H is the " +
                        "mean of the Gram forms before and after coordinate interchange. Extend H " +
                        "by zero on elements with odd parity and use the difference reading on W_n. " +
                        "The Gram form splits into the sum of the two parity-block forms. " +
                        "Both odd probe arguments h' and g'⁻¹h' have zero reading. " +
                        "The first coordinate generator has reading t. The signed mixed moment " +
                        "P(−1,1) is K(g,q) = K(hg,gh) = 1−J. Its inversion P(1,−1) has the same " +
                        "value, so interchange averaging preserves it. A moment with exponents " +
                        "(1,1) is a different reading.")),
                    Paragraph(Text("For example, in the symmetric group on four points let g be the " +
                        "cycle (0 1 2), h the transposition (2 3), and let K(x,y) be the fraction " +
                        "of points on which x and y agree. The input readings are t = 1/4, " +
                        "d = 1/2, and J = 3/4. The signed lattice moment P(−1,1) is 1/4 " +
                        "while P(1,1) is zero. The transported kernel on W_3 has t = 1/4 " +
                        "and J = 3/4, with both odd probe readings zero. This realizes the " +
                        "same nonzero order discrepancy at zero contrast."))),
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
                DescribeRole.Theorem)),
        []));
}
