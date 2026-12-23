using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CliqueDual;

internal sealed class BorosQuestionSixDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/CliqueDual/BorosQuestionSix.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/SetFamilies/boros2026conformality");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite simple graph is isomorphic to its double clique-dual and differs on its original labels.",
        H("Boros et al., Question 6"),
        Blocks(
            Describe.Lean(DescribeId.Create("clique-dual"), DeclarationHandle.Create(Owner + "cliqueDual"),
                H("Clique-dual"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("A clique transversal meets every inclusion-maximal clique. The clique-dual retains the vertex set and joins two distinct vertices when they belong to a common inclusion-minimal clique transversal. The second application uses the maximal cliques of the first dual."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("result"), DeclarationHandle.Create(Owner + "result"),
                H("Isomorphic double dual with a different edge set"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The theorem answers the existence question in Section 9. It uses the graph on labels 0 through 8 supplied by Example 8.4. A verified checker computes the maximal cliques and minimal transversals in each iteration and checks adjacency under the relabeling. Swapping 1 with 6 and 3 with 5 gives the isomorphism. Edge {4, 6} belongs to the original and is absent from the double dual."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("boros-et-al-2026-double-clique-dual-question-6"),
                    ResolutionKind.Proved)))));
}
