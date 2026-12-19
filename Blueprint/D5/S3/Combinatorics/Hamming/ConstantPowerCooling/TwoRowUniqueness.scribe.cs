using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class TwoRowUniquenessDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TwoRowUniqueness.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Four rows determine the missing pair.",
        H("Uniqueness in every biplane with 56 points"),
        Blocks(
            Describe.Lean(DescribeId.Create("two-row-unique"),
                DeclarationHandle.Create(Prefix + "two_row_unique"),
                H("At most one unordered completion"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Fix a completed set of six rows. Ten points occur three times. Counting incidences and pairs of incidences shows that each selected row contains five of these points and every outside row contains at most two. Removing two rows leaves six triple points of multiplicity two. Any new completion must cover them, so it shares a row with the original pair. Single-row uniqueness forces the other row."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TwoRowCompletion"))]));
}
