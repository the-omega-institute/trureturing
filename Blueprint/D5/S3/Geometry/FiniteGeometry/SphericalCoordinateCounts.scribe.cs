using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FiniteGeometry;

internal sealed class SphericalCoordinateCountsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/FiniteGeometry/SphericalCoordinateCounts.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Chambers, walls and poles for the three coordinate great circles.",
        H("The Three Coordinate Great Circles"),
        Blocks(
            Paragraph(Text("I is the three-element coordinate index type, E is its real Euclidean "
                + "space, and B is the Boolean sign type. Chambers are the closed spherical "
                + "point sets indexed by all assignments of signs to the three axes. Walls "
                + "have one omitted coordinate and a sign on each of the other two axes. "
                + "Write I_i for the other axes when i is omitted.")),
            Node("chamber_wall_counts", "Eight chambers and twelve walls", Counts(),
                "A signed unit vector in the chamber distinguishes signs. For walls with "
                + "different omitted axes, a unit vector on an axis retained in just one wall "
                + "distinguishes the two sets. With the same omitted axis, chamber containment "
                + "recovers the retained signs.", DescribeRole.Theorem),
            Node("pole", "Signed coordinate pole", Pole(),
                "The coordinate indexed by i is one for the positive sign and minus one "
                + "for the negative sign. All other coordinates vanish.", DescribeRole.Definition),
            Node("pole_count", "Six poles", EqTo(Call("card", F.Id("Poles")), D(6)),
                "Poles is the range of pole over I and B. Its unit points recover both "
                + "the coordinate and the sign.", DescribeRole.Theorem),
            Node("coordinate_circle_intersection", "Two great circles meet in opposite poles",
                Intersection(),
                "A common point has zero coordinates on both omitted axes. Its remaining "
                + "coordinate has magnitude one.", DescribeRole.Theorem),
            Node("arc", "Signed cosine and sine parameterization", ArcDefinition(),
                "The curve has omitted coordinate i. The signs on its j and k coordinates "
                + "come from the wall assignment, written a(j) and a(k). Here e denotes "
                + "the standard Euclidean coordinate basis.", DescribeRole.Definition),
            Node("wall_eq_arc", "Each wall is a quarter arc", ArcImage(),
                "The interval T is the closed interval from zero to pi over two. A wall point "
                + "has a unique inverse cosine parameter for its oriented j coordinate. "
                + "Its oriented k coordinate is the nonnegative complementary sine.",
                DescribeRole.Theorem),
            Node("arc_injective", "Injectivity on the quarter interval", ArcInjective(),
                "The oriented j coordinate recovers cosine, which is injective on T.",
                DescribeRole.Theorem),
            Node("unit_speed", "Unit-speed parameterization", Speed(),
                "At every real parameter the curve is differentiable. Its velocity is "
                + "the sum of two orthogonal signed coordinate vectors with sine and "
                + "cosine coefficients.", DescribeRole.Theorem),
            Node("scaled_arc_length", "Length at any nonnegative radius", Length(),
                "Length integrates speed over T. Scaling the curve by R multiplies "
                + "its unit speed by R.", DescribeRole.Theorem))));

    private static DocumentBlock.Describe Node(string name, string title, Formula statement,
        string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create("spherical-counts-" + name.Replace('_', '-')),
            DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
    private static Formula EqTo(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Ne(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.NotEqual, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Par(Formula f) => Seq(Open, f, Close);
    private static Formula All(Formula x, Formula type, Formula body) =>
        Seq(Forall, Sp, Par(Seq(x, Sp, Colon, Sp, type)), Comma, Sp, body);
    private static Formula I => F.Id("I");
    private static Formula At(Formula a, Formula i) => new Formula.Subscript(a, i);

    private static Formula Counts() => And(
        EqTo(Call("card", F.Id("Chambers")), D(8)),
        EqTo(Call("card", F.Id("Walls")), D(1, 2)));

    private static Formula Pole()
    {
        Formula i = F.Id("i"), b = F.Id("b");
        return All(i, I, All(b, F.Id("B"),
            EqTo(Call("pole", i, b), Call("single", i, Call("signed", b, D(1))))));
    }

    private static Formula Ex(Formula x, Formula type, Formula body) =>
        Seq(Exists, Sp, Par(Seq(x, Sp, Colon, Sp, type)), Comma, Sp, body);
    private static Formula Implies(Formula a, Formula b) =>
        new Formula.Logic(Par(a), FormulaLogicOperator.Implies, Par(b));
    private static Formula Real => Seq(Mathbb, Grp(F.Id("R")));
    private static Formula HalfPi => new Formula.Fraction(Pi, D(2));
    private static Formula Nonnegative(Formula x) =>
        new Formula.Relation(D(0), FormulaRelationOperator.LessThanOrEqual, x);
    private static Formula Scale(Formula x, Formula v) => Seq(x, Sp, Cdot, Sp, v);
    private static Formula WithAxes(Formula body,
        bool threeDistinct = true)
    {
        Formula i = F.Id("i"), j = F.Id("j"), k = F.Id("k"), a = F.Id("a");
        Formula distinct = And(Ne(i, j), Ne(i, k));
        if (threeDistinct)
            distinct = And(distinct, Ne(j, k));
        Formula signs = new Formula.Power(F.Id("B"), At(I, i));
        return All(i, I, All(j, I, All(k, I,
            Implies(distinct, All(a, signs, body)))));
    }

    private static Formula Arc(Formula t) =>
        Call("arc", F.Id("i"), F.Id("j"), F.Id("k"), F.Id("a"), t);

    private static Formula ArcMap() =>
        Call("arc", F.Id("i"), F.Id("j"), F.Id("k"), F.Id("a"));

    private static Formula ArcDefinition()
    {
        Formula t = F.Id("t"), j = F.Id("j"), k = F.Id("k"), a = F.Id("a");
        Formula x = Scale(Call("signed", Call("a", j), Call("cos", t)), At(F.Id("e"), j));
        Formula y = Scale(Call("signed", Call("a", k), Call("sin", t)), At(F.Id("e"), k));
        return WithAxes(All(t, Real, EqTo(Arc(t), Seq(x, Sp, Plus, Sp, y))), threeDistinct: false);
    }

    private static Formula ArcImage() => WithAxes(
        EqTo(Call("wall", F.Id("i"), F.Id("a")), Call("Image", ArcMap(), F.Id("T"))));

    private static Formula ArcInjective() => WithAxes(
        Call("InjectiveOn", ArcMap(), F.Id("T")));

    private static Formula Speed()
    {
        Formula t = F.Id("t"), v = F.Id("v");
        Formula derivative = Call("HasDerivativeAt", ArcMap(), v, t);
        return WithAxes(All(t, Real, Ex(v, F.Id("E"), And(derivative, EqTo(Call("norm", v), D(1))))));
    }

    private static Formula Length()
    {
        Formula radius = F.Id("R");
        Formula curve = Call("scale", radius, ArcMap());
        Formula length = Call("SpeedIntegral", curve, F.Id("T"));
        return WithAxes(All(radius, Real, Implies(Nonnegative(radius), EqTo(length, Scale(radius, HalfPi)))));
    }

    private static Formula Intersection()
    {
        Formula i = F.Id("i"), j = F.Id("j"), k = F.Id("k"), x = F.Id("x");
        Formula distinct = And(Ne(i, j), And(Ne(i, k), Ne(j, k)));
        Formula common = And(EqTo(Call("norm", x), D(1)),
            And(EqTo(At(x, i), D(0)), EqTo(At(x, j), D(0))));
        Formula commonPoints = Seq(OpenBrace, x, Sp, InMacro, Sp, F.Id("E"),
            Sp, Mid, Sp, common, CloseBrace);
        Formula twoPoles = Seq(OpenBrace, Call("pole", k, F.Id("true")),
            Comma, Sp, Call("pole", k, F.Id("false")), CloseBrace);
        Formula statement = new Formula.Logic(Par(distinct), FormulaLogicOperator.Implies,
            Par(EqTo(commonPoints, twoPoles)));
        return All(i, I, All(j, I, All(k, I, statement)));
    }
}
