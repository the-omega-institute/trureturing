using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class TenPointCoverDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TenPointCover.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Transporting six-row obstructions with ten point labels.",
        H("Local witnesses and full labellings"),
        Blocks(
            Describe.Lean(DescribeId.Create("ten-iff-six"),
                DeclarationHandle.Create(Prefix + "ten_iff_six"),
                H("Ten labels suffice"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Extend ten distinct labels to all 56 points by a permutation. The remaining columns have no marked incidences. Conversely restrict the full labelling to the first ten points."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("transport-ten"),
                DeclarationHandle.Create(Prefix + "transport_ten"),
                H("Transport through incidence containment"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Compose the six row indices and ten column indices verified for each listed support with the given injections. The resulting maps preserve all thirty required incidences."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("ten-cover-bound"),
                DeclarationHandle.Create(Prefix + "ten_cover_bound"),
                H("The conditional bound of 102 blocks"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Assuming the local witness exists for every candidate quotient, the equivalence supplies the six-row hypothesis and hence the packing bound."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/SixRowObstruction"))]));
}
