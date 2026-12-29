using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell;

internal sealed class ProblemThreeDocument : IScribeDocumentDefinition
{
    private const string Dir = "D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/";
    private static readonly LibraryNoteRef Paper = LibraryNoteRef.Create("D5/L/GraphMetrics/mostafa2026cyclomatic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The canonical triangle dumbbell attains the proposed lower bound. A finite score certificate suffices to prove the bound and equality characterization for arbitrary connected bicyclic graphs.",
        H("Sharp bicyclic Goodman–Kruskal gamma bound"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create(Dir + "ProblemThree.gamma_denominator_pos"),
                H("Positive denominator"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text("For every connected finite simple graph of order at least ten with one more edge than vertices, the sum of concordant and discordant pairs for degree and native betweenness is positive."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("result-2"),
                DeclarationHandle.Create(Dir + "ProblemThree.mostafa_problem_3"),
                H("Sharp bound conditional on the finite score certificate"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text("Assume that the finite subdivision cover check equals true. For every order n at least ten the canonical triangle dumbbell is connected, has n plus one edges and attains gamma equal to (10 minus n) divided by (n minus 2). Every connected finite simple graph with the same order and size has a positive gamma denominator and gamma at least this bound. Equality holds exactly for graphs isomorphic to the canonical graph. A graph with a leaf satisfies a strict inequality.")),
                    Paragraph(Text("The leafless classification gives attainment and uniqueness. The count inequalities give strictness for graphs with a leaf at large orders, and the finite subdivision check gives strictness at the remaining orders."))),
                DescribeRole.Theorem))));
}
