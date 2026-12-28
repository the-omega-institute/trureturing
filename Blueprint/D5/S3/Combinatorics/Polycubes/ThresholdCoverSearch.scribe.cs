using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class ThresholdCoverSearchDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "ThresholdCoverSearch";
    private const string Literature = "D5/L/SetFamilies/staudacher2021computing";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A search for at most five minimal feasible sets determines whether a rectangle admits an inclusion cover with at most four rows.",
        H("Finding a Four-Row Inclusion Cover"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("positive-set-quota"),
                DeclarationHandle.Create(Module + ".positive_set_quota"),
                H("A signed threshold is a quota on the positive set"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For natural weights, add the total weight to the integer signed threshold, "
                    + "divide by two, round up, and truncate at zero. The resulting natural quota "
                    + "is met exactly by the positive sets of feasible sign vectors."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("rectangle-cover-search"),
                DeclarationHandle.Create(Module + ".rectangle_cover_search"),
                H("The threshold search decides whether at most four rows cover the family"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create(Literature)),
                Blocks(
                    Paragraph(Text(
                        "Number the bilateral axes in decreasing order of their nonnegative margin gaps. "
                        + "For an aligned sign vector, the weighted score is twice the sum of the gaps "
                        + "on the positive axes minus the sum of all gaps. A positive set is feasible "
                        + "exactly when its gap sum reaches the integer quota. Add the sum of all gaps "
                        + "to the signed threshold, divide by two, round up, and take the maximum with zero.")),
                    Paragraph(Text(
                        "The search branches on selecting or omitting each axis. It prunes a prefix when "
                        + "its sum plus the weight of every remaining axis is below the quota. At the first "
                        + "crossing, the last selected axis has a least gap among those selected. Removing "
                        + "any selected axis therefore makes the sum fall below the quota. For a positive "
                        + "quota every minimal feasible set has a unique first-crossing path. A zero quota "
                        + "returns a single row, the empty set. If the quota exceeds the sum of all gaps, "
                        + "the feasible family and the returned cover are both empty. Each boundary case "
                        + "visits one node. The cited work uses the last-item test with "
                        + "positive integer weights in a recurrence that counts minimal coalitions.")),
                    Paragraph(Text(
                        "If the search exhausts its branches before collecting five sets, the returned sets "
                        + "cover the feasible family by inclusion. Every feasible inclusion cover contains "
                        + "each minimal feasible set, so five distinct outputs certify that every cover "
                        + "has at least five rows. With k bilateral axes and r returned sets the search visits "
                        + "at most 1 + 2kr nodes, including rejected children. This count begins after sorting "
                        + "and excludes the bit cost of arithmetic and the cost of evaluating a least fill tick."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("equal-gap-five-rows"),
                DeclarationHandle.Create(Module + ".equal_gap_five_rows"),
                H("Five unit gaps at quota one give five minimal feasible sets"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "All five left margins are one, all five right margins are two, and the coarse "
                        + "distance is six. The quota is one. The five minimal feasible sets are the five "
                        + "singletons, so the search returns five rows. In the general checker theorem for "
                        + "these margins and distance, cardinality five eliminates the at-most-four branch. "
                        + "The remaining branch gives a lower bound of five on every feasible inclusion cover."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "MembershipParityFill")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "OddClassBoundaryFill")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "OrderedFillProbe"))
        ]));
}
