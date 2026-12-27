using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision;

internal sealed class IntegralEdgeLawDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/IntegralEdgeLaw.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For the form given by the sum of squares plus t times the squared coordinate sum, the product of the "
            + "norms of two vertices of an iterated edge-sum face is a square exactly when both labels are absent "
            + "from the address.",
        H("The edge law for integral edge-sum faces"),
        Blocks(
            Paragraph(Text("The standard basis of an integer lattice is subdivided repeatedly by the central "
                    + "child and the corner children of a labelled tuple. The lengths are measured by an "
                    + "integral quadratic form that is invariant under permutations of the coordinates.")),
            Describe.Lean(
                DescribeId.Create("integral-form"),
                DeclarationHandle.Create(Module + "form"),
                H("The integral quadratic form"),
                StatementSource.FromAuthor(Disp(FormFormula())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("This is the symmetric bilinear form of the quadratic form ∑ x(k)² + t(∑ x(k))² on "
                        + "the integer vectors with coordinates labelled by I. For t = 0 it is the standard "
                        + "inner product."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("integral-root"),
                DeclarationHandle.Create(Module + "standardRoot"),
                H("The standard basis as root"),
                StatementSource.FromAuthor(Disp(RootFormula())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The vector standardRoot(i) is the i-th vector of the standard basis. For three "
                        + "labels the root is the coordinate octant."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("integral-edge-law"),
                DeclarationHandle.Create(Module + "form_edge_law"),
                H("The edge law in integers"),
                StatementSource.FromAuthor(Disp(EdgeLawFormula())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The integer vectors p and q are the vertices with the labels i and j of the face at "
                        + "the address w. Two vertices have equal norms exactly when neither of their labels "
                        + "has occurred as a corner letter. In this case p − q is the difference of the two "
                        + "basis vectors, multiplied by −1 for each of the count(none,w) central letters of the "
                        + "address, and the product of the norms is the square of ⟨p,q⟩ + 1. In all other cases "
                        + "the product lies strictly between two consecutive squares. In particular the product "
                        + "of the two norms is a perfect square exactly when the two norms are equal.")),
                    Paragraph(Text("A real inner product space contains vectors with the inner products 1 + t for equal "
                        + "labels and t for different labels, for example the vectors with coordinates x(k) and "
                        + "one further coordinate √t ∑ x(k). These vectors form a tame tuple, and the additive "
                        + "map that sends the standard basis to them carries the integer faces to the faces of "
                        + "the tame tuple. The gap law for tame tuples gives 0 < |p||q| − ⟨p,q⟩ < 1 for "
                        + "different norms and |p||q| = ⟨p,q⟩ + 1 for equal norms. Squaring, with ⟨p,q⟩ ≥ 0, "
                        + "gives the inequalities and the equation in integers."))),
                DescribeRole.Theorem))));

    private static Formula FormFormula() => new Formula.Aligned([
        Seq(Given("I", Type), Instance(Fn("Fintype", I)), Given("t", Naturals),
            GivenTwo("x", "y", Arrow(I, Integers))),
        Equal(Fn("form", T, X, Y), Add(Par(SumOver(Multiply(At(X), At(Y)))),
            Multiply(Multiply(T, Par(SumOver(At(X)))), Par(SumOver(At(Y))))))]);

    private static Formula SumOver(Formula term) =>
        Seq(new Formula.Subscript(Sum, Seq(K, InMacro, Sp, I)), Sp, term);

    private static Formula At(Formula vector) => new Formula.Apply(vector, [K]);

    private static Formula RootFormula() => new Formula.Aligned([
        Seq(Given("I", Type), Instance(Fn("DecidableEq", I)), GivenTwo("i", "k", I)),
        Equal(Fn("standardRoot", Label, K), Delta(Label, K))]);

    private static Formula Value(Formula left, Formula right) => Fn("form", T, left, right);

    private static Formula Vertex(Formula label) => Fn("face", Constant("standardRoot"), W, label);

    private static Formula Product => Multiply(Value(P, P), Value(Q, Q));

    private static Formula EqualNorms => Equal(Value(P, P), Value(Q, Q));

    private static Formula BasisDifference =>
        Subtract(Fn("standardRoot", Label), Fn("standardRoot", Other));

    private static Formula CentralSign => new Formula.Power(
        Par(new Formula.Negate(Num(1))), Fn("count", Constant("none"), W));

    private static Formula EdgeLawFormula() => new Formula.Aligned([
        Seq(Given("I", Type), Instance(Fn("Fintype", I)), Instance(Fn("DecidableEq", I)),
            Given("t", Naturals), Given("w", Fn("List", Fn("Option", I))), GivenTwo("i", "j", I)),
        Seq(NotEqual(Label, Other), Sp, Implies),
        Seq(Let("p", Vertex(Label)), Comma, Sp, Let("q", Vertex(Other)), Semi),
        Seq(AtMost(Num(0), Value(P, Q)), Sp, Land),
        Seq(Par(Equivalent(EqualNorms, And(Absent(Label), Absent(Other)))), Sp, Land),
        Seq(Open, EqualNorms, Sp, Implies, Sp,
            Equal(Subtract(P, Q), Multiply(CentralSign, Par(BasisDifference))), Sp, Land),
        Seq(Equal(Product, Square(Add(Value(P, Q), Num(1)))), Close, Sp, Land),
        Seq(Open, NotEqual(Value(P, P), Value(Q, Q)), Sp, Implies),
        Seq(Less(Square(Value(P, Q)), Product), Sp, Land, Sp,
            Less(Product, Square(Add(Value(P, Q), Num(1)))), Close, Sp, Land),
        Par(Equivalent(Fn("IsSquare", Product), EqualNorms))]);
    private static Formula I => F.Id("I");
    private static Formula T => F.Id("t");
    private static Formula X => F.Id("x");
    private static Formula Y => F.Id("y");
    private static Formula K => F.Id("k");
    private static Formula W => F.Id("w");
    private static Formula P => F.Id("p");
    private static Formula Q => F.Id("q");
    private static Formula Label => F.Id("i");
    private static Formula Other => F.Id("j");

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

    private static Formula Less(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);

    private static Formula AtMost(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);

    private static Formula Square(Formula value) => new Formula.Power(value, Num(2));

    private static Formula Constant(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Delta(Formula left, Formula right) => Seq(Open,
        Operatorname, Grp(F.Id("if")), Sp, Equal(left, right), Sp,
        Operatorname, Grp(F.Id("then")), Sp, Num(1), Sp,
        Operatorname, Grp(F.Id("else")), Sp, Num(0), Close);

    private static Formula Par(Formula content) => Seq(Open, content, Close);

    private static Formula Absent(Formula label) =>
        new Formula.Not(new Formula.Relation(Fn("some", label), FormulaRelationOperator.MemberOf, W));
}
