using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class FourRowParityEqualityDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "FourRowParityEquality.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "At an extreme point with a two-unit parity loss, four signed rows force two midpoint coordinates.",
        H("Equality in Four-Row Parity Rounding"),
        Blocks(Describe.Lean(
            DescribeId.Create("four-row-parity-equality"),
            DeclarationHandle.Create(Module + "four_row_parity_equality"),
            H("Rigidity at an extreme point"),
            StatementSource.FromAuthor(Statement()),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let I be a finite set of coordinates and J the four-element set Fin 4. "
                    + "The integer endpoints l(i) and u(i) of each interval have matching parity. "
                    + "The coefficient a(j,i) is minus one or one, and c(j) is an arbitrary real offset. "
                    + "Score(j,v) is c(j) plus the sum of a(j,i) times v(i). "
                    + "Vertex(x,t) means that (x,t) is an extreme point of the set of pairs with x in the real box "
                    + "and t at most every row score. Parity(z) means that z lies on the integer box grid "
                    + "with each coordinate congruent to its lower endpoint modulo two.")),
                Paragraph(Text(
                    "OffGrid(x,q) means there is no legal parity value equal to x(q). "
                    + "ParityAt(q,w) means that w is a legal parity value at coordinate q. "
                    + "SignPair(j,i,k,b,d) means a(j,i) is minus one if b is true and one otherwise, "
                    + "and a(j,k) is minus one if d is true and one otherwise. "
                    + "When every legal vector has a row score at most t minus two, the off-grid coordinates "
                    + "are exactly i and k. Each equals the midpoint of adjacent legal values, every row has "
                    + "score t at x, and all four choices of the two Boolean signs occur.")),
                Paragraph(Text(
                    "There are at most three off-grid coordinates by the bound on interior coordinates at a vertex. "
                    + "On each such coordinate, take the two adjacent legal values bracketing x. "
                    + "Every resulting corner is blocked by a row whose loss at that corner is at least two plus its slack at x. "
                    + "For a row the loss drops by exactly two per coordinate changed from its worst corner. "
                    + "Nearest parity rounding loses at most one per off-grid coordinate, so there are at least two. "
                    + "In dimension three each row can block only its worst corner unless the worst loss is at least four, "
                    + "in which case it can also block adjacent corners. Two centers with worst losses at least four "
                    + "have Hamming distance at most one. Two distinct such centers are necessary to cover the cube with four rows. "
                    + "The two corners outside both neighborhoods must be centers of the other two rows. "
                    + "The resulting center set has proportional sign columns on the two coordinates transverse to the edge. "
                    + "Small displacements in opposite directions leave all row scores fixed and contradict extremality.")),
                Paragraph(Text(
                    "In dimension two each row can block only its worst corner, so all four sign pairs occur. "
                    + "Worst losses at opposite corners sum to four. Since each is at least two plus nonnegative slack, "
                    + "both are two and both slacks vanish. Comparing adjacent worst corners forces each midpoint equality.")),
                Paragraph(Text(
                    "For a grouped rectangular score, use the mixed membership coordinates with the unanimous "
                    + "endpoint contributions as row offsets, and relabel the four generators by Fin 4. "
                    + "When the prescribed distance is at least the number of bilateral axes, the exact grouped score bridge extends any legal mixed vector by the "
                    + "favorable unanimous endpoints. Its smallest generator score is bounded "
                    + "by the original grid optimum. An extreme optimum two units above that grid value "
                    + "therefore satisfies the blocking hypothesis."))),
            DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ParityScoreRounding")),
         DocumentEdge.Dependency.Create(GidRef.Create(Directory + "MembershipParityFill"))]));

    private static Formula Apply(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula Statement()
    {
        var x = F.Id("x");
        var t = F.Id("t");
        var z = F.Id("z");
        var j = F.Id("j");
        var i = F.Id("i");
        var k = F.Id("k");
        var q = F.Id("q");
        var w = F.Id("w");
        var b = F.Id("b");
        var d = F.Id("d");
        var eitherAxis = Seq(Open, q, Eq, i, Sp, Lor, Sp, q, Eq, k, Close);
        return Disp(new Formula.Aligned([
            Seq(Apply("FourRowParityBox", F.Id("I"), F.Id("l"), F.Id("u"), F.Id("a"), F.Id("c")),
                Sp, Land, Sp, Apply("Vertex", x, t)),
            Seq(Land, Sp, Open, Forall, Sp, z, Comma, Sp, Apply("Parity", z), Sp, Rightarrow, Sp,
                Exists, Sp, j, Comma, Sp, Apply("Score", j, z), Sp, Le, Sp, t, Minus, D(2), Close),
            Seq(Rightarrow, Sp, Exists, Sp, i, Comma, Sp, k, Comma, Sp, i, Sp, Neq, Sp, k, Sp, Land, Sp,
                Open, Forall, Sp, q, Comma, Sp, Apply("OffGrid", x, q), Sp, Leftrightarrow, Sp, eitherAxis, Close),
            Seq(Land, Sp, Open, Forall, Sp, q, Comma, Sp, eitherAxis, Sp, Rightarrow, Sp,
                Exists, Sp, w, Comma, Sp, Apply("ParityAt", q, w), Sp, Land, Sp,
                Apply("ParityAt", q, Seq(w, Plus, D(2))), Sp, Land, Sp,
                Apply("x", q), Eq, w, Plus, D(1), Close),
            Seq(Land, Sp, Open, Forall, Sp, j, Comma, Sp, Apply("Score", j, x), Eq, t, Close,
                Sp, Land, Sp, Open, Forall, Sp, b, Comma, Sp, d, Comma, Sp, Exists, Sp, j, Comma, Sp,
                Apply("SignPair", j, i, k, b, d), Close)
        ]));
    }
}
