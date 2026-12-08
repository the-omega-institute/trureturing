using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;

internal sealed class BlochKernelPlaneDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact Bloch kernel plane and frame-free Gram moments",
        H("Exact Bloch kernel plane and frame-free Gram moments"), Blocks(
            Describe.Lean(DescribeId.Create("bloch-cross-rank-two"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/BlochKernelPlane.cross_rank_two_iff"),
                H("Rank two is equivalent to perpendicular kernel lines"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For the literal rectangular cross matrix, transposition transports its kernel isomorphically to the first kernel intersected with the annihilator of the second. The rank-two criterion follows with no common eigenframe hypothesis."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("bloch-kernel-plane-factor"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/BlochKernelPlane.actual_kernel_plane_factor"),
                H("The common kernel plane supplies independently injective factors"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An orthonormal input frame is constructed from the common annihilator plane. The two discarded kernel directions cancel on different sides of the original cross product, and the two image factors remain independently injective."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("bloch-projector-gram-readout"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/BlochKernelPlane.cross_gram_projector_invariants"),
                H("The Gram trace and product are independent of the frame"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The exact first trace equals the uncompressed Gram trace. The second singular-value invariant is the product of the compressed Gram determinants, each computed by trace identities on the same projector without choosing a frame for evaluation."))), DescribeRole.Theorem))));
}
