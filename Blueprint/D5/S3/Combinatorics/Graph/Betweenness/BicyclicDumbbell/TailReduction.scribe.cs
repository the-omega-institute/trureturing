using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell;

internal sealed class TailReductionDocument : IScribeDocumentDefinition
{
    private const string Dir = "D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/";
    private static readonly LibraryNoteRef Paper = LibraryNoteRef.Create("D5/L/GraphMetrics/mostafa2026cyclomatic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The strict score condition on the remaining four-core representatives suffices for the sharp gamma bound at every order at least ten.",
        H("The bicyclic gamma theorem from the four-core tail"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create(Dir + "TailReduction.mostafa_problem_3_of_tail_scores"),
                H("Sharp bound under the remaining score condition"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text("Assume the strict score inequality for each connected decoding of the ordered four-core keys after the first six hundred entries. The canonical triangle dumbbell at order n at least ten is connected with n plus one edges, has positive gamma denominator, and attains gamma equal to (10 minus n) divided by (n minus 2). Every connected bicyclic graph at that order has positive denominator and gamma at least the bound. Equality is equivalent to graph isomorphism with the canonical dumbbell. A graph with a leaf satisfies strict inequality."))),
                DescribeRole.Theorem))));
}
