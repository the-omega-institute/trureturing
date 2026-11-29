using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class DihedralKernelReductionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which group kernels can be realized at a fixed rotation and reflection?",
        H("Fixed dihedral probes for overlap and order discrepancy"),
        Blocks(
            Paragraph(Text("Let G be any group and K a real kernel on G, normalized on the diagonal, " +
                "entrywise nonnegative, symmetric, invariant under simultaneous left and right translations, " +
                "and positive semidefinite on every finite indexed list with real coefficients. " +
                "For probes g and h write t = K(1,g), d = K(1,h) − K(g,h), and J = 1 − K(gh,hg). " +
                "The input contrast d is unrestricted.")),
            Describe.Lean(DescribeId.Create("cyclic-profile"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/DihedralKernelReduction.IsProfile"),
                H("Positive-definite cyclic reading profile"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A profile F on the additive group ZMod m has F(0) = 1, " +
                    "F(k) ≥ 0, and F(−k) = F(k). The quadratic form of the difference kernel " +
                    "F(b−a) is nonnegative for every finite indexed list and all real coefficients. " +
                    "Indexed lists can repeat points, including when reduced modulo m."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("profile-reduction"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/DihedralKernelReduction.finite_profile_reduction"),
                H("Pullback to a cyclic profile"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Whenever g raised to n equals the identity, there is such a profile " +
                        "on ZMod (2n) with F(1) = t and F(2) = 1−J. The profile takes rational values if " +
                        "K has rational entries. This transfer accepts a source group in any universe. " +
                        "At n = 0 the hypothesis is automatic and ZMod 0 is the integer group.")),
                    Paragraph(Text("Apply the fixed cyclic reduction of CoordinateInterchangeKernel and " +
                        "restrict its output kernel to the two cyclic coordinates. Its identity reading H " +
                        "is invariant under swap and inversion. Use the path x(2k) = (k,−k), " +
                        "x(2k+1) = (k+1,−k) in the lattice, with Euclidean division for negative indices. " +
                        "For integers a and b the displacement x(b)−x(a) is x(b−a) or its negative swap. " +
                        "These displacements give the same H reading, so the Gram matrix for F(b−a) " +
                        "is the Gram matrix at x(a) and x(b). The first two nonzero probes on the path " +
                        "are (1,0) and (1,−1). Reading them gives t and 1−J.")),
                    Paragraph(Text("For positive n, adding 2n to the index changes the integer path by " +
                        "(n,−n), which vanishes in the lattice modulo n. Thus the profile has period " +
                        "dividing 2n. The theorem permits source orders properly dividing n and " +
                        "permits the profile to have a smaller period."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("dihedral-reduction"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/DihedralKernelReduction.finite_reduction"),
                H("Realization at the fixed dihedral probes"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Under the same hypotheses there is a kernel on DihedralGroup (2n) " +
                        "with the same hypotheses, with overlap t, contrast zero, and discrepancy J " +
                        "at r 1 and sr 0. Rational entries of K give rational entries of the realization. " +
                        "For positive n, Mathlib's orderOf_r_one, orderOf_sr and nat_card give rotation " +
                        "order 2n, reflection order 2 and carrier cardinality 4n. At n = 0 the probes are " +
                        "unit translation and reflection about zero on the integer line.")),
                    Paragraph(Text("On rotations use the profile F, and on reflections use zero. The " +
                        "finite Gram form splits into two profile forms using the rotation and reflection " +
                        "masks on the coefficient list. The reflection and its displacement from the " +
                        "rotation have zero reading. The displacement from rs to sr is r squared, " +
                        "giving discrepancy 1−F(2)."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("attainable-dihedral"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/DihedralKernelReduction.attainable_iff_dihedral"),
                H("Exact attainable pairs on the infinite dihedral group"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For groups in Type, a real pair (t,J) is attainable exactly when " +
                    "a kernel on the infinite dihedral group gives that pair at the prescribed probes " +
                    "with contrast zero. The forward implication specializes the transfer at n = 0. " +
                    "The reverse implication takes the dihedral group itself as the source."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("attainable-integer-profile"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/DihedralKernelReduction.attainable_iff_profile"),
                H("Exact attainable pairs from integer profiles"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For groups in Type, a real pair (t,J) is attainable exactly when " +
                    "an integer profile as above has F(1) = t and F(2) = 1−J. The reverse implication " +
                    "uses the zero extension to the infinite dihedral group."))),
                DescribeRole.Theorem),
            Paragraph(Text("These are the arbitrary-group readings used in Quantum Geometry, §25.1.4. " +
                "The auxiliary supremum comparisons, the full trigonometric moment representation, " +
                "density statements, and the strict-separation and least-period classifications " +
                "belong to the written analysis."))),
        []));
}
