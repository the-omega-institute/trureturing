using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProjectionRange;

internal sealed class SightProjectionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/ProjectionRange/SightProjection.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Coordinate projection weights and visible orientations for a sightline.",
        H("The Coordinate Sightline Projection"),
        Blocks(
            Paragraph(Text("Let I be a finite index type with decidable equality, and let K be a field. "
                + "Directions and axes are coordinate vectors in K indexed by I. The weight and visibility "
                + "theorems use a linear order on K compatible with the field operations. "
                + "The visibility count does not need finiteness of I.")),
            Node("squareSum", "Squared coordinate sum", NormFormula(),
                "Square each coordinate and sum over the coordinate set.", DescribeRole.Definition),
            Node("basisAxis", "Coordinate axis", AxisFormula(),
                "The standard basis vector has coordinate one at its own index and zero elsewhere.",
                DescribeRole.Definition),
            Node("screenAxis", "The screen component of an axis", ScreenFormula(),
                "Subtract the component parallel to the sightline. For a zero denominator, Lean's "
                + "division returns zero. The projection law uses a nonzero sightline.", DescribeRole.Definition),
            Node("principal_axis", "A sightline along an axis", PrincipalFormula(),
                "The selected coordinate vanishes from the screen. Every other basis vector is unchanged.",
                DescribeRole.Theorem),
            Node("projection_laws", "Orthogonality, total weights and axis collapse", ProjectionLaws(),
                "The nonzero direction has a positive squared coordinate sum. Expand the square of "
                + "the screen vector and combine its cross term with the axial square. The same coordinate "
                + "sum makes the screen orthogonal to the direction. The axial weights add to one, so "
                + "the transverse weights add to the number of axes minus one and cannot all equal one. "
                + "An axis collapses exactly when the sightline is a nonzero scalar multiple of that axis.",
                DescribeRole.Theorem),
            Node("visible", "Visibility of a signed coordinate axis", VisibilityFormula(),
                "True selects the positive orientation. The open half-space tests a strict inequality.",
                DescribeRole.Definition),
            Node("visible_count", "Visible orientations count the nonzero coordinates", CountFormula(),
                "Forget the sign of a visible axis. At every nonzero coordinate there is exactly one "
                + "sign with a positive signed value, and a zero coordinate contributes neither sign. "
                + "Here card is the natural cardinality, which returns zero on infinite types.",
                DescribeRole.Theorem))));

    private static DocumentBlock.Describe Node(string name, string title, Formula statement,
        string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create("sight-projection-" + name.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.FromAuthor(Disp(statement)),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), role);

    private static Formula Index => F.Id("I");
    private static Formula Directions => new Formula.Power(F.Id("K"), Index);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
    private static Formula EqTo(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Par(Formula x) => Seq(Open, x, Close);
    private static Formula Bind(Formula x, Formula type) => Seq(x, Sp, Colon, Sp, type);
    private static Formula All(Formula x, Formula t, Formula body) =>
        Seq(Forall, Sp, Par(Bind(x, t)), Comma, Sp, body);
    private static Formula Norm(Formula v) => Call("squareSum", v);
    private static Formula Axis(Formula i) => Call("basisAxis", i);
    private static Formula Screen(Formula v, Formula i) => Call("screenAxis", v, i);
    private static Formula Coord(Formula v, Formula i) => new Formula.Subscript(v, i);
    private static Formula Sq(Formula x) => new Formula.Power(x, D(2));
    private static Formula Prod(Formula a, Formula b) => Seq(a, Sp, Times, Sp, b);
    private static Formula Sub(Formula a, Formula b) => Seq(a, Sp, Minus, Sp, b);
    private static Formula SumAt(Formula i, Formula body) =>
        Seq(new Formula.Subscript(F.Sum, Seq(i, Sp, InMacro, Sp, Index)), Sp, body);
    private static Formula Share(Formula v, Formula i) => new Formula.Fraction(Sq(Coord(v, i)), Norm(v));
    private static Formula If(Formula condition, Formula yes, Formula no) =>
        Seq(Call("if", Par(condition)), Sp, Call("then", yes), Sp, Call("else", no));

    private static Formula NormFormula()
    {
        Formula v = F.Id("v"), j = F.Id("j");
        return All(v, Directions, EqTo(Norm(v), SumAt(j, Sq(Coord(v, j)))));
    }

    private static Formula AxisFormula()
    {
        Formula i = F.Id("i"), j = F.Id("j");
        return All(i, Index, All(j, Index, EqTo(Coord(Axis(i), j), If(EqTo(j, i), D(1), D(0)))));
    }

    private static Formula ScreenFormula()
    {
        Formula v = F.Id("v"), i = F.Id("i"), j = F.Id("j");
        return All(v, Directions, All(i, Index, All(j, Index, EqTo(Coord(Screen(v, i), j),
            Sub(Coord(Axis(i), j), Prod(new Formula.Fraction(Coord(v, i), Norm(v)), Coord(v, j)))))));
    }

    private static Formula PrincipalFormula()
    {
        Formula k = F.Id("k"), i = F.Id("i");
        return All(k, Index, All(i, Index, EqTo(Screen(Axis(k), i), If(EqTo(i, k), D(0), Axis(i)))));
    }

    private static Formula ProjectionLaws()
    {
        Formula v = F.Id("v"), i = F.Id("i"), j = F.Id("j");
        Formula screen = Norm(Screen(v, i));
        Formula transverse = EqTo(screen, Sub(D(1), Share(v, i)));
        Formula orthogonal = EqTo(SumAt(j, Prod(Coord(Screen(v, i), j), Coord(v, j))), D(0));
        Formula longitudinalTotal = EqTo(SumAt(i, Share(v, i)), D(1));
        Formula transverseTotal = EqTo(SumAt(i, screen), Sub(Call("card", Index), D(1)));
        Formula noFullScreen = Seq(Neg, Par(All(i, Index, EqTo(screen, D(1)))));
        Formula nonzero = Seq(Neg, Par(EqTo(v, D(0))));
        Formula scalar = F.Id("a");
        Formula parallel = Seq(Exists, Sp, Par(Bind(scalar, F.Id("K"))), Comma, Sp,
            And(Seq(Neg, Par(EqTo(scalar, D(0)))), EqTo(v, Seq(scalar, Sp, Cdot, Sp, Axis(i)))));
        Formula collapse = All(i, Index,
            new Formula.Logic(EqTo(Screen(v, i), D(0)), FormulaLogicOperator.Iff, Par(parallel)));
        return All(v, Directions, new Formula.Logic(nonzero, FormulaLogicOperator.Implies,
            Par(And(Par(All(i, Index, And(transverse, orthogonal))),
                And(longitudinalTotal, And(transverseTotal, And(noFullScreen, Par(collapse))))))));
    }

    private static Formula SignedAxes => Prod(Index, F.Id("Bool"));
    private static Formula Visible(Formula v, Formula a) => Call("visible", v, a);

    private static Formula VisibilityFormula()
    {
        Formula v = F.Id("v"), a = F.Id("a");
        Formula vi = Coord(v, new Formula.Subscript(a, D(1)));
        Formula condition = new Formula.Relation(D(0), FormulaRelationOperator.LessThan,
            If(EqTo(new Formula.Subscript(a, D(2)), F.Id("true")), vi, Seq(Minus, vi)));
        return All(v, Directions, All(a, SignedAxes,
            new Formula.Logic(Visible(v, a), FormulaLogicOperator.Iff, condition)));
    }

    private static Formula CountFormula()
    {
        Formula v = F.Id("v"), a = F.Id("a"), i = F.Id("i");
        Formula SetOf(Formula x, Formula type, Formula condition) =>
            Seq(OpenBrace, Bind(x, type), Sp, Mid, Sp, condition, CloseBrace);
        return All(v, Directions, EqTo(Call("card", SetOf(a, SignedAxes, Visible(v, a))),
            Call("card", SetOf(i, Index, Seq(Neg, Par(EqTo(Coord(v, i), D(0))))))));
    }
}
