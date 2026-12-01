using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery;

internal sealed class OrthogonalSyndromeDecodingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite orthogonal syndrome copies preserve the complete logical matrix. The decoder here is support-restricted; complete-positive extension and global bundle statements are not asserted by these declarations.",
        H("OrthogonalSyndromeDecoding"),
        Blocks(
            Paragraph(Text(
                "For repeated independent Pauli errors with perfect syndrome extraction and "
                + "a prescribed correction each round, the conditional logical channel has "
                + "character coefficients equal to products of the per-syndrome coefficients. "
                + "Their vector is the smallest exact decoder state for reconstructing that "
                + "channel at a known round. The Czartowski and Binder Library entry gives "
                + "the proof and distinguishes this requirement from choosing a final correction.")),
            Paragraph(Text(
                "For stationary positive biases in a repetition code, the rational rank of "
                + "their log ratios controls the growth of the exact state count and its entropy. "
                + "A homogeneous three-bit code requires a single syndrome count. A calibrated "
                + "time-varying example requires all binary patterns of nonzero syndromes. "
                + "With access to the retained state, the conditional entropy of the discarded "
                + "history is the raw history entropy minus the retained state's entropy.")),
            Describe.Lean(
                DescribeId.Create("decoding-syndrome-block"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/OrthogonalSyndromeDecoding.decoding_syndrome_block"),
                H("decoding syndrome block"),
            StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Finite orthogonal syndrome copies preserve the complete logical matrix. The decoder here is support-restricted; complete-positive extension and global bundle statements are not asserted by these declarations."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("orthogonal-syndrome-recovery"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/OrthogonalSyndromeDecoding.orthogonal_syndrome_recovery"),
                H("orthogonal syndrome recovery"),
            StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Finite orthogonal syndrome copies preserve the complete logical matrix. The decoder here is support-restricted; complete-positive extension and global bundle statements are not asserted by these declarations."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("syndrome-transport-orthogonal"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/OrthogonalSyndromeDecoding.syndrome_transport_orthogonal"),
                H("syndrome transport orthogonal"),
            StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Finite orthogonal syndrome copies preserve the complete logical matrix. The decoder here is support-restricted; complete-positive extension and global bundle statements are not asserted by these declarations."))),
                DescribeRole.Theorem))));
}
