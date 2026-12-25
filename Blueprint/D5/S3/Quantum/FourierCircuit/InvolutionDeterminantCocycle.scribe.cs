using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;

internal sealed class InvolutionDeterminantCocycleDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Complementary involution-sector transfer matrices have opposite squared determinants; the cyclic determinant identity forbids three full sector-frame pairs.",
        H("Involution determinant cocycle"),
        Blocks(
            Describe.Lean(DescribeId.Create("involution-pair-determinant-opposite"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/InvolutionDeterminantCocycle.pair_determinant_opposite"),
                H("Complementary sector determinant obstruction"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two three-by-three unitary matrices A and B are the two literal sector overlap transfers. "
                    + "Assume corresponding entry squared moduli sum to two thirds and the real part of A times the conjugate of B vanishes at each entry. "
                    + "The squared determinants sum to zero. The proof reuses the protected Jarlskog universal quartet and real-rephasing theorem. "
                    + "Both the nondegenerate and real-rephasable cases, including an exceptional zero entry, are included."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("involution-no-three-full-frames"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/InvolutionDeterminantCocycle.no_three_full_involution_frames"),
                H("No three mutually flat full involution sector frames"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Take three literal unitary frames in each of the two three-dimensional sectors. "
                    + "Require the complementary modulus and real-part vanishing tests for every actual relative pair, "
                    + "as in the two-point Fourier cross-packet condition. Their squared determinants are opposite on each edge. "
                    + "But each sector's cyclic product of relative determinants is one, contradicting three opposite signs. "
                    + "The theorem concerns fully doubled sector frames, not arbitrary symmetry-free MUB quartets."))), DescribeRole.Theorem))));
}
