using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class TwoRowCompletionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TwoRowCompletion.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Completing four biplane rows.",
        H("Unordered pairs of additional rows"),
        Blocks(
            Describe.Lean(DescribeId.Create("two-row-bound"),
                DeclarationHandle.Create(Prefix + "two_row_bound"),
                H("At most two completions"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Fix four rows in a symmetric 2-(56,11,2) design. If a completion exists, one old row has four points of even old multiplicity. Each completion pairs those points. Two already occur together in another old row, so they cannot be paired. The partner of one of them determines one new row by column intersections and the other by single-row uniqueness."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OddRowCompletion")),
         DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/SixRowProfile"))]));
}
