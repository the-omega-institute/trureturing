using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HoffmanLondon;

internal sealed class PathFourExtremalDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/TriangleFreeGraphs/galvin2025hoffmanlondon");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Among trees of each finite order, the path uniquely minimizes the number of homomorphisms to the four-vertex path.",
        H("The path minimizes the four-vertex path homomorphism count"),
        Blocks(
            Describe.Lean(DescribeId.Create("strict-path-four-comparison"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/HoffmanLondon/PathFourExtremal.homCount_pathFour_lt_of_not_iso_pathGraph"),
                H("Strict comparison with the path"), StatementSource.FromAuthor(Comparison()),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("Here card is Nat.card, and GraphIso is the type of simple-graph isomorphisms between the two graphs.")),
                    Paragraph(Text("This is an independent formal derivation of the four-vertex special case of [Galvin et al., Theorem 4.6, PDF p. 16](https://arxiv.org/pdf/2512.23828v1#page=16).")),
                    Paragraph(Text("Split independent sets according to whether they contain a leaf. The two counts come from deleting just the leaf or deleting both the leaf and its unique neighbor. On a path this yields the Fibonacci recurrence.")),
                    Paragraph(Text("The same recurrence gives a lower bound for every forest. An isolated vertex gives a strict bound once the forest has at least two vertices. In the leaf case, equality forces equality in both smaller forests. Their preconnectedness and the absence of cycles imply that the leaf's neighbor has at most one other neighbor. All other vertices inherit the bound of two neighbors from the smaller forest.")),
                    Paragraph(Text("In a tree with this neighbor bound, a longest path spans every vertex. An edge to a vertex outside the path would extend it at an endpoint or give an interior vertex a third neighbor. Acyclicity rules out additional edges. The orientation factor of two converts the independent-set comparison into the homomorphism comparison."))),
                DescribeRole.Theorem)
        )));

    private static Formula Comparison()
    {
        var vertices = F.Id("V");
        var tree = F.Id("G");
        var path = Call("pathGraph", Call("card", vertices));
        var target = Call("pathGraph", D(4));
        var nonpath = new Formula.Not(Call("Nonempty", Call("GraphIso", tree, path)));
        var strict = new Formula.Relation(Call("homCount", path, target),
            FormulaRelationOperator.LessThan, Call("homCount", tree, target));
        var body = new Formula.Logic(Call("IsTree", tree), FormulaLogicOperator.Implies,
            new Formula.Logic(nonpath, FormulaLogicOperator.Implies, strict));
        return Disp(All("V", Seq(F.Id("Type"), Star),
            Seq(OpenBracket, Call("Finite", vertices), CloseBracket, Sp,
                All("G", Call("SimpleGraph", vertices), body))));
    }

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);

    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);
}
