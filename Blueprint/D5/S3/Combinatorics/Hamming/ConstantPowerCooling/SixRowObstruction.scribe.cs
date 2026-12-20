using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class SixRowObstructionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/SixRowObstruction.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A common six-row obstruction to free involution lifts.",
        H("Six rows and ten columns"),
        Blocks(
            Describe.Lean(DescribeId.Create("common-pattern"),
                DeclarationHandle.Create(Prefix + "common_pattern"),
                H("A common six-row pattern"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each of the five supports has the same submatrix on six rows and ten columns. The explicit relabellings check all sixty entries in each support."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("six-inconsistent"),
                DeclarationHandle.Create(Prefix + "six_inconsistent"),
                H("Fifteen rectangle equations contradict parity"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each row pair yields one rectangle. Each used cell occurs twice in the fifteen equations. Their sum in the field of two elements is both zero and one."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exclude-six-full"),
                DeclarationHandle.Create(Prefix + "exclude_six_full"),
                H("Excluding a full packing under local coverage"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Assume every candidate quotient contains the thirty marked incidences. Lifting the labelled point and block orbits would give signs on the six rows, contradicting parity."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("six-cover-bound"),
                DeclarationHandle.Create(Prefix + "six_cover_bound"),
                H("A conditional bound of 102 blocks"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The block count is even and at most 112. Above 102, invariant completion gives a full packing, excluded under the same local coverage assumption."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OrbitCover"))]));
}
