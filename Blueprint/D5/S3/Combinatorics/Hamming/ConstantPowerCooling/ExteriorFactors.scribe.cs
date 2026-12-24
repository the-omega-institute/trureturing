using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class ExteriorFactorsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ExteriorFactors.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two-factorizations of exterior row classes.",
        H("Three colors on seven rows"),
        Blocks(
            Describe.Lean(DescribeId.Create("exterior-factors"),
                DeclarationHandle.Create(Prefix + "exterior_factors"),
                H("Factorization from six traces"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Six four-point traces on a seven-point set determine a closure. For each core point, the three core rows missing it color the pairs of exterior rows through it. Each color supplies two neighbors per vertex. Unique exterior ownership separates the colors, so the three pairs exhaust all six neighbors. Two triangles of distinct colors force a common center and the complementary triangle in the third color."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ThirdTriangle"))]));
}
