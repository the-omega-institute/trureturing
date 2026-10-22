using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.PerfectMatchings;

internal sealed class DeformedJucysMurphyWalkDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Certificates/coulter2025weingarten");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The original alternating walk reaches every vertex in its matching component within the number of available labels.",
        H("Completeness of the Native Matching Walk"),
        Blocks(
            Paragraph(Text(
                "Let P(k) be the original fixed-point-free involutive partner maps on Fin(2k), "
                + "and let e(k) pair consecutive labels. The native walk starts at x, traverses an "
                + "identity edge on its first step, then a matching edge, and repeats these two colours. "
                + "Component(p,x,y) is connectivity in the union of the identity and p edges. "
                + "Its definition uses Connected(matchingPerm(p),matchingPerm(e(k)),x,y), so its "
                + "rotation permutation is matchingPerm(p) * matchingPerm(e(k)). "
                + "This is the graph of Coulter and Do, arXiv:2506.04002v1, Definition 4.1, "
                + "with every label shifted down by one. Decide denotes Boolean truth, "
                + "and Mod denotes the natural-number remainder.")),
            Describe.Lean(DescribeId.Create("native-walk-colour"),
                DeclarationHandle.Create(
                    "D5/S3/Combinatorics/PerfectMatchings/DeformedJucysMurphyWalk.walk_colour"),
                H("Step Parity and Product Orbit"),
                StatementSource.FromAuthor(Colour()), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "A native walk position lies in the product orbit of its starting vertex "
                    + "exactly when its step index is even. The other parity is the distinct "
                    + "orbit exchanged by either matching. This parity identity determines "
                    + "the Boolean tracked by the maximum-anchored charge scan."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("bounded-native-coverage"),
                DeclarationHandle.Create(
                    "D5/S3/Combinatorics/PerfectMatchings/DeformedJucysMurphyWalk.walk_covers_component"),
                H("Every Component Vertex Occurs Before Step 2k"),
                StatementSource.FromAuthor(Coverage()), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Two steps apply the product of the matching and identity permutations. "
                    + "The two-orbit decomposition puts even and odd positions in disjoint "
                    + "product orbits. Equal visited vertices therefore have the same position parity, "
                    + "and equality propagates along their tails. In the shortest first-hit prefix of the native walk to y, a repeated "
                    + "vertex would remove an even closed segment and yield an earlier visit to y. "
                    + "The entire shortest-walk prefix is consequently injective into Fin(2k), "
                    + "which bounds its last index strictly by 2k. Conversely, each native step "
                    + "is an actual graph edge."))), DescribeRole.Theorem),
            Paragraph(Text(
                "No simplicity assumption is imposed on the union graph: an identity edge may "
                + "also be a p edge. Such a doubled edge is a two-vertex component, whose product "
                + "permutation has two singleton orbits. Those orbits are retained throughout. "
                + "The theorem includes every k; when k=0 there are no input vertices. "
                + "This is a traversal theorem for the existing native algorithm. It neither "
                + "constructs a coset-type partition nor asserts the cut/join/twist count or "
                + "either clause of Coulter–Do Conjecture 5.8.")))));

    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);
    private static Formula Colour()
    {
        var k = F.Id("k"); var p = F.Id("p"); var x = F.Id("x"); var n = F.Id("n");
        var rotation = Multiply(Call("matchingPerm", p), Call("matchingPerm", Call("e", k)));
        return Disp(All("k", F.Id("Nat"), All("p", Call("P", k),
            All("x", Call("Fin", Multiply(Num(2), k)), All("n", F.Id("Nat"),
                Equal(Call("Decide", Call("SameCycle", rotation, x, Call("walk", p, x, n))),
                    Call("Decide", Equal(Call("Mod", n, Num(2)), Num(0)))))))));
    }
    private static Formula Coverage()
    {
        var k = F.Id("k"); var p = F.Id("p"); var x = F.Id("x");
        var y = F.Id("y"); var n = F.Id("n");
        var size = Multiply(Num(2), k); var vertex = Call("Fin", size);
        var exists = new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("n"),
            F.Id("Nat"), new Formula.Logic(
                new Formula.Relation(n, FormulaRelationOperator.LessThan, size), FormulaLogicOperator.And,
                Equal(Call("walk", p, x, n), y)));
        return Disp(All("k", F.Id("Nat"), All("p", Call("P", k), All("x", vertex,
            All("y", vertex, new Formula.Logic(Call("Component", p, x, y),
                FormulaLogicOperator.Iff, exists))))));
    }
}
