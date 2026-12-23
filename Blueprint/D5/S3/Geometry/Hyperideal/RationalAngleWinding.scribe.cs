using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal;
internal sealed class RationalAngleWindingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rational directions and exact half-plane winding",
        H("Rational directions and exact half-plane winding"),
        Blocks(
            Describe.Lean(DescribeId.Create("exact-winding-certificate"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/RationalAngleWinding.exact_cutoff"),
                H("Rational directions and exact half-plane winding"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A direction is a Gaussian integer proportional to a unit vector. For positive increments smaller than a half-turn, each change of half-plane contributes exactly one crossing. This compares an arbitrary sum to a full turn without approximating pi."))),
                DescribeRole.Theorem))));
}
