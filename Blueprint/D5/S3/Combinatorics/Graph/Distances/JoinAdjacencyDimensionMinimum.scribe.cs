using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances;

internal sealed class JoinAdjacencyDimensionMinimumDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionMinimum.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphMetrics/khanhayathaidar2026adjacencyjoins");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The first counterexample to the additive four bound has twelve vertices.",
        H("Least order for failure of the additive four bound"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("join-adjacency-source-witness-graph"),
                DeclarationHandle.Create(Owner + "H44"),
                H("The source graph H₄,₄"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Index the four rows and three columns from zero. Two vertices are adjacent exactly when their rows differ and either their columns differ or both columns are zero."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("join-adjacency-counterexample-order"),
                DeclarationHandle.Create(Owner + "CounterexampleOrder"),
                H("Counterexample orders"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "An order n belongs to the set when some finite simple graph H of that order has a join with a 4-generator and adim₄(H) + 4 < adim₄(K₁ + H)."))),
                DescribeRole.Definition),
            WitnessResult("H44_join_generator_eq_univ", "join-adjacency-witness-saturation",
                "Every 4-generator of the join is the entire vertex set",
                "For the new vertex and the column-zero vertex of any row, the four distinguishers are the new vertex and that entire row. The four tests together force all thirteen vertices."),
            WitnessResult("H44_join_adim", "join-adjacency-witness-join-dimension", "Join dimension thirteen",
                "The entire 13-vertex join is a 4-generator by finite pair tests, and every 4-generator of the join contains all thirteen vertices."),
            WitnessResult("H44_adim", "join-adjacency-witness-dimension", "Original dimension eight",
                "The eight vertices in columns one and two form a 4-generator by finite pair tests. The slope bound and the join dimension thirteen force every 4-generator of H₄,₄ to have at least eight vertices."),
            Describe.Lean(
                DescribeId.Create("join-adjacency-remark-seven-four-least-order"),
                DeclarationHandle.Create(Owner + "least_counterexample_order_four"),
                H("The least counterexample order in Remark 7.4"),
                StatementSource.FromAuthor(Disp(Seq(
                    Operatorname, Grp(F.Id("IsLeast")), Sp, Open, Sp,
                    Operatorname, Grp(F.Id("CounterexampleOrders")), Sp, Comma, Sp, D(1, 2), Sp, Close))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Here CounterexampleOrders is the set of natural numbers n satisfying CounterexampleOrder(n). The verified source graph has order twelve and dimensions eight and thirteen, so it violates the additive four bound. The uniform bound through order eleven excludes every smaller feasible counterexample, including order eleven."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("khan-hayat-haidar-2026-remark-7-4-least-counterexample-order"),
                    ResolutionKind.Proved))),
        []));

    private static DocumentBlock WitnessResult(string name, string id, string heading, string explanation) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(heading),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);
}
