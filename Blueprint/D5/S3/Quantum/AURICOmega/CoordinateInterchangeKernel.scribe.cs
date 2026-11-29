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
            Describe.Lean(DescribeId.Create("simultaneous-coordinate-interchange"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/CoordinateInterchangeKernel.simultaneous_reduction"),
                H("One kernel for every first-coordinate probe"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let A be a commutative group, G a group, f a homomorphism " +
                        "from A to G, and h a fixed element of G. Suppose the real kernel K on G " +
                        "is normalized on the diagonal, entrywise nonnegative, symmetric and " +
                        "bi-invariant, with positive semidefinite Gram matrices on every finite " +
                        "indexed list. On the semidirect product of A × A by the group of order " +
                        "two acting by coordinate interchange, there is a single kernel L with " +
                        "the same properties. For every e in A the first-coordinate probe (e,1) " +
                        "has the overlap of f(e) under K. Against the flip it has zero contrast " +
                        "and the order discrepancy of f(e) against h under K. If K has rational " +
                        "entries, L has rational entries.")),
                    Paragraph(Text("Write k(x) = K(1,x), let q(b) = h⁻¹f(b)h, and set " +
                        "P(a,b) = k(f(a)q(b)). Left invariance reconstructs K from k, and right " +
                        "invariance makes k central. Moving q(b)⁻¹ cyclically through the reading " +
                        "and using commutativity in A gives " +
                        "K(f(a)q(b),f(c)q(d)) = P(a⁻¹c,b⁻¹d). Thus the difference kernel of P " +
                        "has the original Gram form on the list of ordered products, including " +
                        "lists with repeated points.")),
                    Paragraph(Text("Average P(a,b) and P(b,a), extend the averaged function by zero " +
                        "on the odd coset, and take the difference kernel. Averaging preserves " +
                        "Gram positivity and the new Gram form splits into the two parity blocks. " +
                        "Both contrast entries vanish because the flip and its left translate by " +
                        "the inverse first probe have odd parity. Centrality identifies P(e,1) " +
                        "with P(1,e). The signed reading P(e⁻¹,e) equals K(f(e),q(e)), which is " +
                        "the comparison of hf(e) and f(e)h by left invariance. Gram symmetry " +
                        "makes the profile invariant under inversion, so the transposed argument " +
                        "(e,e⁻¹) gives the same reading. All entries of L are averages of two " +
                        "source entries or zero."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cyclic-coordinate-interchange"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/CoordinateInterchangeKernel.fixed_cyclic_reduction"),
                H("Transfer to a fixed cyclic coordinate-interchange group"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Assume the same kernel hypotheses and suppose g raised to n " +
                        "equals the identity. The power homomorphism from the additive group " +
                        "ZMod n sends the unit step to g. Apply the simultaneous reduction to this " +
                        "homomorphism and evaluate at the unit step. " +
                        "On the semidirect product W_n of two copies of the additive group ZMod n " +
                        "by the cyclic group of order two acting by coordinate interchange, there is " +
                        "a kernel L satisfying all the same hypotheses. With probes the first " +
                        "coordinate generator and the interchange, L has overlap t, contrast zero, " +
                        "and discrepancy J. If all entries of K are rational, so are those of L. " +
                        "Taking n = 0 uses ZMod 0, the integers, and imposes no restriction on g.")),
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
                        "isomorphism and preserves the probe orders and readings. At positive n " +
                        "the fixed carrier and its lift are finite, including n = 1 where the " +
                        "first probe is the identity. At n = 0 the power condition is automatic, " +
                        "the base is the integer lattice, and orderOf = 0 denotes infinite " +
                        "order."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("attainable-projection"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/CoordinateInterchangeKernel.attainable_iff_fixed"),
                H("Exact attainable projection at zero contrast"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("In any universe, a real pair (t,J) is attainable with the " +
                        "stated kernel hypotheses if and only if it is attainable on the fixed " +
                        "integer coordinate-interchange group W = W_0 with the prescribed two probes " +
                        "and d = 0. The forward direction uses the cyclic transfer with n = 0. " +
                        "For the reverse direction, lift W to the source universe and pull L back " +
                        "along the projection to W. Each lifted Gram test is the test on the list " +
                        "of projected points, and the lifted probes give the same readings. " +
                        "At every attainable pair the minimum of the absolute contrast is zero.")),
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
