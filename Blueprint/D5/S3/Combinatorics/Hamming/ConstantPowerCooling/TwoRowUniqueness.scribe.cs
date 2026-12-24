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
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("concurrent-bound"),
                DeclarationHandle.Create(Prefix + "concurrent_bound"),
                H("Seven possible extensions of three concurrent rows"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Choose the second intersection of the first two rows. Eleven rows contain this point. Exclude the two fixed rows and the two diagonals joining it to the other second intersections. The link of a selected row cannot contain a triangle, and an outside row contains at most two triple points, so these exclusions are distinct. Each remaining row determines at most one extension by four-row uniqueness."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("six-force-seventh"),
                DeclarationHandle.Create(Prefix + "six_force_seventh"),
                H("Six extensions force a seventh"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each of six extensions has six new triple points and shares at most one with each other extension. Pick one exclusive point per extension. The three unused rows cover each chosen point at least twice. Together with the fixed rows they have ten points of multiplicity at least three, exhausting the pair intersections and forcing odd use."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TwoRowCompletion"))]));
}
