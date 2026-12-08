using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using Fm = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.MetricSparsification;

internal sealed class SeparatedRepresentativesDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Analysis/guolizhangzhu2026packing");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Strictly separated representatives of disjoint finite lists",
        H("Strictly separated representatives of disjoint finite lists"), Blocks(
        Paragraph(Text("The finite selection argument is Lemma 2.8 of the cited source, in the stronger form valid for every real R. Fix an arbitrary metric space X, a real R and a natural N at least one. Every closed R-ball is finite and has at most N points. For any finite index type I and pairwise disjoint finite lists L(i) of at least 4N actual points, one can select a point from each list so that all distances between distinct selected indices are strictly greater than R. No global finiteness or countability assumption on X is made.")),
        Describe.Lean(DescribeId.Create("exists-separated-representatives"),
            DeclarationHandle.Create("D5/S3/Geometry/MetricSparsification/SeparatedRepresentatives.exists_separated_representatives"),
            H("Simultaneous separated selection"),
            StatementSource.FromAuthor(Disp(SelectionStatement())),
            AssessedProvenance.FromLiterature(Source), Blocks(
            Paragraph(Text("In the formula, B(x,R) is the actual closed metric ball, FiniteSet means set finiteness, ncard is set natural cardinality, and card is finite-list cardinality. The function type I to Finset(X) specifies the lists. Pairwise disjointness means Disjoint(L(i),L(j)) for every i distinct from j. All displayed metric distances use the supplied MetricSpace instance.")),
            Paragraph(Text("For a finite set s of indices, let a(s) count all separated partial choices on s. For a fixed point y in a new list, a bad partial choice has a coordinate i whose chosen point z lies in the closed R-ball about y. Disjointness makes the map (i,z) to z injective, so at most N such conflicting coordinate-point pairs exist. Fixing a coordinate value and deleting that coordinate injects its fiber into the partial choices on s minus that coordinate.")),
            Paragraph(Text("Strong induction proves 2N a(s) at most a(s union {l}) whenever l is outside s. The smaller-set inequalities bound every conflicting fiber after multiplication by 2N; summing over at most N pairs bounds twice the number of bad partial choices by a(s). Counting pairs of a partial choice and a point in L(l), then separating good and bad pairs, gives card(L(l)) a(s) at most twice a(s union {l}). The hypothesis card(L(l)) at least 4N yields the induction inequality. The empty partial choice has count one, so all finite partial-choice counts are positive. A choice on all indices gives the required points.")),
            Paragraph(Text("The theorem includes every real R, empty index types and empty ambient spaces whenever the hypotheses hold, and R=0. For negative R the closed balls are empty and strict separation follows from nonnegative distances; the same counting proof applies uniformly. Restricting to nonnegative R recovers the source's range without a separate corollary. The proof uses finite I to enumerate partial choices, positive N and the list sizes to ensure positive extension counts, ball finiteness and its cardinal bound to count conflicts, and disjointness to count each conflicting point only once. Dropping disjointness can prevent selection: five identical lists containing four points have no distinct representatives, even at R=0 with singleton balls. This boundary example is checked separately from the theorem. The constant 4N is the elementary source bound. The sharper Haxell bound mentioned in Remark 2.9 is outside this statement.")),
            Paragraph(Text("This is a formalization of a known finite argument. The source uses the selection result in the construction leading to Proposition 2.7; no nuclear-dimension or Property A assertion is concluded here."))))
        )));

    private static Formula I(string name) => Fm.Id(name);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Ex(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Le(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Lt(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula And(Formula a, Formula b) =>
        Seq(Open, a, Close, Sp, Land, Sp, Open, b, Close);
    private static Formula Imp(Formula a, Formula b) =>
        Seq(Open, a, Close, Sp, Fm.Implies, Sp, Open, b, Close);

    private static Formula SelectionStatement()
    {
        var x = I("X"); var index = I("I"); var r = I("R"); var n = I("N");
        var l = I("L"); var i = I("i"); var j = I("j"); var y = I("y");
        var point = I("x");
        Formula App(Formula f, Formula a) => Seq(f, Open, a, Close);
        Formula Ne(Formula a, Formula b) => Call("Ne", a, b);
        var ball = Call("B", point, r);
        var balls = All("x", x, And(Call("FiniteSet", ball), Le(Call("ncard", ball), n)));
        var disjoint = All("i", index, All("j", index,
            Imp(Ne(i, j), Call("Disjoint", App(l, i), App(l, j)))));
        var sizes = All("i", index, Le(Multiply(Num(4), n), Call("card", App(l, i))));
        var member = All("i", index, Call("Mem", App(y, i), App(l, i)));
        var separated = All("i", index, All("j", index,
            Imp(Ne(i, j), Lt(r, Call("dist", App(y, i), App(y, j))))));
        var result = Ex("y", Call("Function", index, x), And(member, separated));
        var body = All("R", I("Real"), All("N", I("Nat"),
            All("L", Call("Function", index, Call("Finset", x)),
                Imp(And(Le(Num(1), n),
                    And(balls, And(disjoint, sizes))), result))));
        return All("X", I("Type"), Seq(OpenBracket, Call("MetricSpace", x), CloseBracket, Sp,
            All("I", I("Type"), Seq(OpenBracket, Call("Finite", index), CloseBracket, Sp, body))));
    }
}
