using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.LadderCut;

internal sealed class BipartiteLadderCollapseDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderCollapse.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The neighborhood triangles collapse in exactly 2n elementary steps onto two labeled cycles.",
        H("Free pairs and the two labeled cycles"),
        Blocks(
            Node("cycle-next", "cycleNext", "Successor on the retained edges", DescribeRole.Definition,
                "Advance one column and keep the bipartition color. A rail step followed by a rung step has precisely this effect."),
            Node("cycle-pair", "cyclePair", "Retained edge", DescribeRole.Definition,
                "An edge joins a vertex to its same-color successor."),
            Node("return", "cycle_return_iff", "Exact return times", DescribeRole.Theorem,
                "After k steps the column has advanced by k modulo n and the color is unchanged. The vertex returns exactly when n divides k."),
            Node("orbit-labels", "orbitLabels", "A turn enumerates the color class", DescribeRole.Definition,
                "From a starting vertex, translate each offset in Fin n by its column. Subtraction recovers the offset from any vertex of the same color."),
            Node("orbit-iterate", "orbitLabels_eq_iterate", "Orbit labels agree with successive steps", DescribeRole.Theorem,
                "The vertex at offset j is the j-fold iterate of the retained-edge successor. Together with the color-class bijection, this identifies the two actual collections of vertex labels."),
            Node("cycles", "cycles", "The two cycle complexes", DescribeRole.Definition,
                "The nonempty faces are precisely the subsets of the same-color successor edges. For n ≥ 5 this gives one n-cycle in each color."),
            Node("collapse", "collapseToCycles", "Elementary free-pair sequence", DescribeRole.Definition,
                "Each rail-neighbor pair lies in a unique original neighborhood triangle. Removing an earlier pair deletes no other triangle. The sequence removes each pair and its triangle and leaves exactly the same-color successor edges and their vertices."),
            Node("collapse-pairs", "collapseToCycles_pairs", "Exact count and lower faces", DescribeRole.Theorem,
                "The selected sequence has length 2n. The set of its lower faces is the image of all original vertices under the rail-neighbor pair map."))));

    private static DocumentBlock Node(string id, string declaration, string title,
        DescribeRole role, string text) => Describe.Lean(
            DescribeId.Create("ladder-collapse-" + id), DeclarationHandle.Create(Owner + declaration), H(title),
            role == DescribeRole.Theorem
                ? StatementSource.FromAuthor(Disp(Proposition(declaration)))
                : StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))), role);

    private static Formula Proposition(string declaration)
    {
        var n = F.Id("n");
        var v = F.Id("v");
        var k = F.Id("k");
        var j = F.Id("j");
        var vertex = Call("Vertex", n);
        var pairs = Call("pairs", Call("collapseToCycles", F.Id("h")));
        var lowerFaces = Call("toFinset", Call("map", F.Id("lower"), pairs));
        var allRailPairs = Call("image", F.Id("railPair"), Call("univ", vertex));
        var bound = new Formula.Relation(D(5), FormulaRelationOperator.LessThanOrEqual, n);
        var body = declaration switch
        {
            "cycle_return_iff" => All("v", vertex, All("k", F.Id("Nat"),
                new Formula.Logic(Eq(Call("iterate", F.Id("cycleNext"), k, v), v),
                    FormulaLogicOperator.Iff, Call("divides", n, k)))),
            "orbitLabels_eq_iterate" => All("v", vertex, All("j", Call("Fin", n),
                Eq(Call("val", Call("orbitLabels", v, j)),
                    Call("iterate", F.Id("cycleNext"), Call("val", j), v)))),
            "collapseToCycles_pairs" => All("h", bound, new Formula.Logic(
                Eq(Call("length", pairs), new Formula.Binary(D(2), FormulaBinaryOperator.Multiply, n)),
                FormulaLogicOperator.And, Eq(lowerFaces, allRailPairs))),
            _ => throw new System.ArgumentOutOfRangeException(nameof(declaration))
        };
        return All("n", F.Id("Nat"), Seq(OpenBracket, Call("NeZero", n), CloseBracket, Comma, Sp, body));
    }

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);
    private static Formula Eq(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
}
