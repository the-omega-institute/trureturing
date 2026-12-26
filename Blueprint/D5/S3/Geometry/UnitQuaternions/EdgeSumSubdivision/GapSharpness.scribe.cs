using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision;

internal sealed class GapSharpnessDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/GapSharpness.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Over all edges with different norms of iterated edge-sum faces, the gap has the supremum one exactly when "
            + "there are at least three labels, and the value one is not attained. For two labels the gap has a "
            + "maximum smaller than one.",
        H("Sharpness of the gap law"),
        Blocks(
            Paragraph(Text("The product of the norms of two vertices of an iterated edge-sum face exceeds "
                    + "their inner product by at most one. The theorem shows that the bound cannot be "
                    + "improved for the edges whose vertices have different norms, provided that there "
                    + "are at least three labels, and it gives the best bound for two labels.")),
            Describe.Lean(
                DescribeId.Create("form-gap"),
                DeclarationHandle.Create(Module + "gap"),
                H("The gap of two integer vectors"),
                StatementSource.FromAuthor(Disp(GapFormula())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For the positive definite form ∑ x(k)² + t(∑ x(k))² the gap is the product of the "
                        + "two norms minus the inner product. It is nonnegative by the Cauchy–Schwarz "
                        + "inequality."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("gap-sharpness"),
                DeclarationHandle.Create(Module + "isLUB_gap_iff"),
                H("The supremum over edges with different norms"),
                StatementSource.FromAuthor(Disp(SharpFormula())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("G is the set of the gaps of all edges with different norms, over all addresses. The "
                        + "edges with equal norms have gap one. On the other edges the value one does not "
                        + "occur, and it is the least upper bound of the gaps exactly when there are at least "
                        + "three labels. For two labels the gaps have the maximum √((1+t)(2+4t)) − (1+2t). For "
                        + "t = 0 this is √2 − 1.")),
                    Paragraph(Text("Let there be three different labels i, j and k. If the corner letter k is repeated l "
                        + "times, the vertices p and q with the labels i and j become p + lc and q + lc, where "
                        + "c is the vertex with the label k. The gap of this edge converges to half of |p−q|² − "
                        + "⟨p−q,c⟩²/|c|² as l grows. Along the addresses that consist of a letters k, one "
                        + "letter j and l letters k, the limit is 1 − (1+t)(a+1)/(1+(a+1)²+t(a+2)²). It tends "
                        + "to one as a grows. The label j occurs in these addresses, so the two norms are "
                        + "different.")),
                    Paragraph(Text("For two labels the Gram determinant of every face equals its value 1 + 2t for the "
                        + "root. With D for the inner product of the two vertices the gap is √(D²+1+2t) − D, "
                        + "which decreases as D grows. The root has D = t. The central child exchanges the two "
                        + "vectors, so it does not change D, and a corner child adds to D the squared norm of "
                        + "the vertex that it keeps. The squared norms are at least 1 + t. The two norms are "
                        + "different only if a corner letter occurs, and then D ≥ 1 + 2t. The first corner "
                        + "child has the vertices e(i) + e(j) and e(j) with the squared norms 2 + 4t and 1 + t "
                        + "and D = 1 + 2t, so it attains the maximum. The maximum is smaller than one because "
                        + "(1+t)(2+4t) < (2+2t)².")),
                    Paragraph(Text("For fewer than two labels there are no such edges, and G is empty."))),
                DescribeRole.Theorem))));

    private static Formula Value(Formula left, Formula right) => Fn("form", T, left, right);

    private static Formula GapFormula() => new Formula.Aligned([
        Seq(Given("I", Type), Instance(Fn("Fintype", I)), Given("t", Naturals),
            GivenTwo("x", "y", Arrow(I, Integers))),
        Equal(Fn("gap", T, X, Y),
            Subtract(Multiply(Root(Value(X, X)), Root(Value(Y, Y))), Value(X, Y)))]);

    private static Formula Vertex(Formula label) => Fn("face", Constant("standardRoot"), W, label);

    private static Formula SharpFormula() => new Formula.Aligned([
        Seq(Given("I", Type), Instance(Fn("Fintype", I)), Instance(Fn("DecidableEq", I)),
            Given("t", Naturals)),
        Seq(Let("G", Seq(OpenBrace, Fn("gap", T, Vertex(Label), Vertex(Other)), Colon, Sp,
            Member(W, Fn("List", Fn("Option", I))), Comma, Sp, Label, Comma, Sp, Other, InMacro, Sp, I, Comma))),
        Seq(NotEqual(Value(Vertex(Label), Vertex(Label)), Value(Vertex(Other), Vertex(Other))), CloseBrace, Semi),
        And(new Formula.Not(Member(Num(1), Gaps)),
            And(Par(Equivalent(Fn("IsLUB", Gaps, Num(1)), AtMost(Num(3), Fn("card", I)))),
                Par(new Formula.Logic(Equal(Fn("card", I), Num(2)), FormulaLogicOperator.Implies,
                    Fn("IsGreatest", Gaps, Subtract(
                        Root(Multiply(Par(Add(Num(1), T)), Par(Add(Num(2), Multiply(Num(4), T))))),
                        Par(Add(Num(1), Multiply(Num(2), T)))))))))]);
    private static Formula I => F.Id("I");
    private static Formula T => F.Id("t");
    private static Formula X => F.Id("x");
    private static Formula Y => F.Id("y");
    private static Formula W => F.Id("w");
    private static Formula Label => F.Id("i");
    private static Formula Other => F.Id("j");
    private static Formula Gaps => F.Id("G");

    private static Formula Fn(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula Type => Seq(Operatorname, Grp(F.Id("Type")));

    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Integers => Seq(Mathbb, Grp(F.Id("Z")));

    private static Formula Let(string name, Formula value) =>
        Seq(Operatorname, Grp(F.Id("let")), Sp, F.Id(name), Colon, Eq, Sp, value);

    private static Formula Given(string names, Formula type) =>
        Seq(Forall, Sp, F.Id(names), Colon, Sp, type, Comma, Sp);

    private static Formula GivenTwo(string first, string second, Formula type) =>
        Seq(Forall, Sp, F.Id(first), Comma, Sp, F.Id(second), Colon, Sp, type, Comma, Sp);

    private static Formula Instance(Formula content) => Seq(OpenBracket, content, CloseBracket, Sp);

    private static Formula Arrow(Formula source, Formula target) => new Formula.TypeArrow(source, target);

    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);

    private static Formula Equivalent(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Iff, right);

    private static Formula AtMost(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);

    private static Formula Member(Formula element, Formula set) =>
        new Formula.Relation(element, FormulaRelationOperator.MemberOf, set);

    private static Formula Root(Formula radicand) => Seq(Sqrt, Grp(radicand));

    private static Formula Constant(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Par(Formula content) => Seq(Open, content, Close);
}
