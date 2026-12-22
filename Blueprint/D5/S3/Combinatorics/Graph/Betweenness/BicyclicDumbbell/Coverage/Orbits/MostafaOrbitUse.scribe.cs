using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Orbits;

internal sealed class MostafaOrbitUseDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/Orbit5Full.";
    private static readonly LibraryNoteRef Paper = LibraryNoteRef.Create("D5/L/GraphMetrics/mostafa2026cyclomatic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every candidate in the five-core residual cover satisfies the strict native score inequality needed for Mostafa's sharp bicyclic bound.",
        H("Five-core residual candidate obstruction"),
        Blocks(
            Describe.Lean(DescribeId.Create("five-core-claim"),
                DeclarationHandle.Create(Owner + "claim"),
                H("A five-core candidate violating strictness"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(Paragraph(Text(
                    "The obstruction is a subdivision code c with five core vertices and six core edges that satisfies Candidate, belongs to residualCoreCover 5, and violates 4 * codeD c < (Fintype.card c.Vertex - 6) * codeC c."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("five-core-refutation"),
                DeclarationHandle.Create(Owner + "result"),
                H("The five-core obstruction is impossible"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text(
                        "The orbit cover gives a connected candidate representative isomorphic to the proposed code. The exact orbit keys are the ordered concatenation of the eleven blocks, which contain all 150 original rows. Each row checks adjacency, geodesic multiplicities, scaled scores, and the strict margin for that representative.")),
                    Paragraph(Text(
                        "The isomorphism preserves the vertex cardinality and both native pair counts, so the strict margin holds for the proposed code as well. For a given candidate and its residual-cover membership, assuming failure of the strict inequality would construct the refuted obstruction. This recovers the strict inequality in the five-core branch of the original cover check."))),
                DescribeRole.Theorem))));
}
