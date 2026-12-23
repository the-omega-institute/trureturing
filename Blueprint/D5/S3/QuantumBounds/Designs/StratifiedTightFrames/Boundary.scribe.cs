using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuantumBounds.Designs.StratifiedTightFrames;

internal sealed class StratifiedTightFramesBoundaryDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Boundary.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Positive layer counts for orthonormal bases and regular simplices.",
        H("Stratified Tight Frames Boundary"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesboundary-exists-suntf-square"),
                DeclarationHandle.Create(Prefix + "exists_suntf_square"),
                H("exists_suntf_square"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For each positive dimension D and positive layer count R, repeating the identity matrix gives a SUNTF at N = D over any RCLike field."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesboundary-exists-suntf-real-simplex"),
                DeclarationHandle.Create(Prefix + "exists_suntf_real_simplex"),
                H("exists_suntf_real_simplex"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For each positive dimension D and positive layer count R, repeating a real regular simplex gives a real SUNTF at N = D + 1."))),
                DescribeRole.Theorem))));
}
