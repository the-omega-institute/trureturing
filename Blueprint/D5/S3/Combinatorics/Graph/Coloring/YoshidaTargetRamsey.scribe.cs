using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring;

internal sealed class YoshidaTargetRamseyDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Coloring/YoshidaTargetRamsey.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/yoshida2026targetramsey");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The ordinary and target Ramsey numbers agree for the six-edge targets with a five-edge matching.",
        H("Target Ramsey numbers for six-edge graphs with a large matching"),
        Blocks(
            Describe.Lean(DescribeId.Create("ramsey-chain"), DeclarationHandle.Create(Prefix + "HasRamseyChain"),
                H("Ramsey chains in a red–blue complete graph"),
                StatementSource.FromAuthor(Disp(Call("HasRamseyChain", FormulaDsl.Id("R"), FormulaDsl.Id("G")))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "This predicate expresses Yoshida’s Definition 1.1 for finite complete hosts and " +
                    "finite isolate-free targets with at least one edge. " +
                    "The red graph R and its complement give the two colors on the complete host. " +
                    "For a target G of positive size m, link i has i edges, lies in one color, and " +
                    "shares no host edge with any other link. The chosen color may vary with i. " +
                    "An injective graph homomorphism from link i to link i + 1 witnesses ordinary " +
                    "subgraph containment. The final link is isomorphic to G."))),
                DescribeRole.Definition),
            Exact("path-four-three-edges", "pathFourThreeEdges_exact", "Four-vertex path and three edges",
                "pathFourThreeEdges", 14,
                "Decompose the host into mixed wedges until three are reserved or the remaining complete " +
                "graph is monochromatic. A monochromatic four-vertex path exists in every coloring on five " +
                "vertices. After placing the terminal link, its maximum degree of two allows the residual " +
                "five-edge matching by the tight Tutte deletion bound. A red clique on nine vertices in " +
                "a host of order thirteen gives the lower bound."),
            Exact("path-three-four-edges", "pathThreeFourEdges_exact", "Three-vertex path and four edges",
                "pathThreeFourEdges", 15,
                "The terminal link is a monochromatic three-vertex path with four reserved edges. " +
                "Its deletion removes a triangle-free graph of maximum degree two, so every remaining " +
                "triple of vertices has an available edge. Mixed wedges and this triple condition give " +
                "the residual five-edge matching. A red clique on ten vertices in a host of order " +
                "fourteen gives the lower bound."),
            Exact("six-matching-edges", "sixMatching_exact", "Six disjoint edges",
                null, 17,
                "Successively select monochromatic matchings of sizes six through one. A mixed wedge " +
                "reserves an edge for either color, with both choices supported away from the recursive " +
                "matching. Deleting a selected matching raises the missing degree by at most one. " +
                "A red clique on eleven vertices in a host of order sixteen gives the lower bound."))));

    private static DocumentBlock Exact(string id, string declaration, string title, string? target,
        byte n, string proof)
    {
        var graph = target is null ? Call("matchingGraph", D(6)) : FormulaDsl.Id(target);
        var ordinary = Equal(Call("R", graph), Seq(D((byte)(n / 10)), D((byte)(n % 10))));
        var chain = Equal(Call("TR", graph), Seq(D((byte)(n / 10)), D((byte)(n % 10))));
        return Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title),
            StatementSource.FromAuthor(Disp(new Formula.Logic(ordinary, FormulaLogicOperator.And, chain))),
            AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(proof)), Paragraph(Text(
                "The clique coloring has a blue vertex cover smaller than the required matching. " +
                "Below the avoiding host order, colorings restrict along vertex inclusions. " +
                "At the asserted order the chain also supplies the ordinary monochromatic copy. " +
                "The two equalities are stated as least positive forcing orders."))),
            DescribeRole.Theorem);
    }

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);

    private static Formula Equal(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
}
