using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class IntervalThresholdObstructionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Polycubes/IntervalThresholdObstruction";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Three one-axis winning extensions impose a necessary condition on row orders.",
        H("A threshold obstruction to two-change row orders"),
        Blocks(
            Describe.Lean(DescribeId.Create("restrict-changes"),
                DeclarationHandle.Create(Module + ".restrict_changes"),
                H("Restriction can only remove membership changes"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a Boolean column on a nonempty finite row order, each adjacent change in a strictly increasing subsequence contains a full-order change in its own interval. Thus the subsequence has at most as many changes as the original order."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("minimal-inside"),
                DeclarationHandle.Create(Module + ".minimal_inside"),
                H("A winning coalition contains a minimal winner"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a finite numbered axis set with natural weights and quota, every winning subset contains a winning subset all of whose proper subsets lose."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("winning"),
                DeclarationHandle.Create(Module + ".winning"),
                H("Winning sets"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A set wins when the sum of its nonnegative weights meets the quota."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("minimal-winner"),
                DeclarationHandle.Create(Module + ".minimalWinner"),
                H("Minimal winning sets"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A set is a minimal winner if it wins and every proper subset loses."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("threshold-three-extensions-obstruct-two-changes"),
                DeclarationHandle.Create(Module + ".threshold_three_extensions_obstruct_two_changes"),
                H("Three one-axis extensions force three changes"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix nonnegative integer weights and a common quota. Let X be losing and let " +
                        "three distinct axes outside X each make it win when adjoined separately. " +
                        "If a minimal winner contains all three axes, then in any listing of all " +
                        "minimal winners at least one of the three membership columns changes at " +
                        "least three times. Repetitions in the listing are allowed.")),
                    Paragraph(Text(
                        "Each one-axis extension contains a minimal winner that includes its new axis. " +
                        "In the three selected columns these winners restrict to the three singleton " +
                        "rows. The winner containing all three axes gives the all-ones row. Restrict " +
                        "the given listing to these four rows in their original order. Each change " +
                        "in the restriction needs a change between two consecutive retained rows, " +
                        "and those intervals of edges are disjoint.")),
                    Paragraph(Text(
                        "Suppose that each of the three columns changes at most twice on the line. " +
                        "Closing the restricted order to a circle adds at most one change and gives an even " +
                        "count, which must then be at most two. Each column of the four-row " +
                        "restriction has two ones, which must be cyclic neighbors under this bound. The " +
                        "all-ones row would need three distinct neighbors, so some column has " +
                        "at least three changes even on the original line. This gives a necessary " +
                        "condition for a two-change order. Other obstructions to that order can " +
                        "remain when this configuration is absent."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Combinatorics/Polycubes/IntervalRowFiber"))
        ]));
}
