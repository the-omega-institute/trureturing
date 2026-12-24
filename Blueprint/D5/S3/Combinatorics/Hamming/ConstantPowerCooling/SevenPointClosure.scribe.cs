using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class SevenPointClosureDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/SevenPointClosure.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Seven-point closure in a biplane.",
        H("Six four-point intersections force a seventh"),
        Blocks(
            Describe.Lean(DescribeId.Create("seven-point-closure"),
                DeclarationHandle.Create(Prefix + "seven_point_closure"),
                H("A unique further row"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Suppose six rows of a (56,11,2) biplane each meet a fixed seven-point set in four points. The row moments show that each outside point occurs at most once among the six rows. Every other row therefore meets the seven-point set. The 50 remaining intersection sizes sum to 53 and their squares sum to 65. Exactly one size is four and the other 49 are one."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/QuotientColumns"))]));
}
