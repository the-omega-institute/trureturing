using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class ProjectionMatchingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ProjectionMatching.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Common coordinates for K7 projections and matching bounds.",
        H("Matching criterion"),
        Blocks(
            Describe.Lean(DescribeId.Create("projection-matching"),
                DeclarationHandle.Create(Prefix + "tiles_classification"),
                H("Finite difference classes"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Three translation factors partition the nonzero differences of F7. The accompanying ProjectionMatching theorem proves that locally incompatible simultaneous charts form a matching and can be glued along its endpoints."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TranslationFactors"))]));
}
