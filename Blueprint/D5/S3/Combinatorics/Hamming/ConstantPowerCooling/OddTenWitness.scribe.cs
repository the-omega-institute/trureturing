using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class OddTenWitnessDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OddTenWitness.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Ten points from six rows.",
        H("Constructing a witness from odd point multiplicities"),
        Blocks(
            Describe.Lean(DescribeId.Create("odd-ten-witness"),
                DeclarationHandle.Create(Prefix + "odd_ten_witness"),
                H("Six odd-use rows yield a ten-point witness"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Label the six rows and group their ten triple points by incidence. Summing the pointwise counts gives the balance equations. The classification of triples identifies a relabelling of the ten columns. Each column occurs at an actual point, and distinct column signatures force the chosen points to be distinct."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/SixRowProfile")),
         DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TripleClassification")),
         DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TenPointCover"))]));
}
