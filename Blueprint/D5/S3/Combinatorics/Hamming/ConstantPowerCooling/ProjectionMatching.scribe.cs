using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class ProjectionMatchingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ProjectionMatching.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Common coordinates for K7 projections.",
        H("Matching criterion"),
        Blocks(
            Describe.Lean(DescribeId.Create("projection-matching"),
                DeclarationHandle.Create(Prefix + "projection_matching"),
                H("Gluing local coordinates"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two translation factors force the third by exhausting the three difference classes. If distinct blocks sharing either endpoint have incompatible projections, simultaneous charts require distinct endpoints and hence at most seven blocks. Conversely a matching lets us extend the chosen charts separately on both sides while preserving any joint constraint on each pair."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TranslationFactors"))]));
}
