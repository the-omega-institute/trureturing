using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances;

internal sealed class ApexWienerRefutationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Distances/ApexWienerRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphMetrics/knorskrekovskitepeh2023wiener");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two five-vertex cliques sharing one vertex attain the Wiener maximum at order nine and exact apex index six.",
        H("A counterexample to the apex-tree Wiener conjecture"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("apex-wiener-claim"),
                DeclarationHandle.Create(Owner + "claim"),
                H("The balanced dumbbell conjecture"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Conjecture 67 of arXiv:2303.11405v1 ranges over every ℓ ≥ 3 and n ≥ ℓ + 1. "
                    + "For a connected graph G on Fin n, exact apex index ℓ means that deleting "
                    + "some ℓ vertices leaves an induced tree and every smaller deletion fails. "
                    + "The Wiener index sums shortest-path distances once per distinct unordered pair. "
                    + "If W(H) ≤ W(G) for every connected H on Fin n of exact apex index ℓ, the "
                    + "claim asserts that G is isomorphic to the dumbbell built from disjoint "
                    + "cliques of orders ⌈ℓ/2⌉ and ⌊ℓ/2⌋ and a path of order n − ℓ, with one "
                    + "attachment edge from each path endpoint to its designated clique."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("apex-wiener-refutation"),
                DeclarationHandle.Create(Owner + "result"),
                H("A nine-vertex maximizer with a different edge count"),
                StatementSource.FromAuthor(Disp(new Formula.Not(FormulaDsl.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "The cliques on {0,1,2,3,4} and {0,5,6,7,8} share vertex 0. "
                        + "Vertices 1, 0, and 5 induce a path. A connected induced tree that "
                        + "omits 0 lies in one clique and has at most two vertices. With 0 "
                        + "retained, three further survivors force two in a common clique "
                        + "with 0, giving a triangle. The minimum deletion count is six.")),
                    Paragraph(Text(
                        "An induced four-vertex path or claw would let a competitor delete "
                        + "only five vertices. The proof takes a maximum-cardinality "
                        + "disconnected induced vertex set and uses the path obstruction "
                        + "to prove a complete join with its complement. The claw obstruction "
                        + "makes each join part's induced complement triangle-free. "
                        + "Mantel's bound in the two nonempty parts gives at most sixteen "
                        + "nonedges, and the join makes every nonedge have distance two. "
                        + "The Wiener index of any competitor is at most 36 + 16.")),
                    Paragraph(Text(
                        "The witness has twenty pairs at distance one and sixteen at "
                        + "distance two, so its Wiener index is 52. It attains the global "
                        + "maximum, and its twenty edges differ from the ten of the "
                        + "specified dumbbell D₃(3,3)."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("knor-skrekovski-tepeh-2023-apex-wiener"),
                    ResolutionKind.Refuted))),
        []));
}
