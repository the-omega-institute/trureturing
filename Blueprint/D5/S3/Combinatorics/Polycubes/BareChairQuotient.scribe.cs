using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class BareChairQuotientDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Polycubes/BareChairQuotient.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Integer block quotients of the corner-deleted box and their exact fiber cardinalities.",
        H("The Bare Chair Block Quotient"),
        Blocks(
            Paragraph(Text("Write P for the integer triples. The predicate cell(s,p) keeps the integer "
                + "points of the side-2s box outside its upper corner of side s.")),
            Node("blockQuotient", "Coordinatewise integer division", Definition(),
                "Divide each coordinate by the natural block width using Euclidean integer division.",
                DescribeRole.Definition),
            Node("blockQuotient_mem", "The preimage of the unit chair", Membership(),
                "For positive width, a coordinate lies in the side-2h interval precisely when its "
                + "quotient is zero or one. It lies in the upper half precisely when its quotient "
                + "is one, so the corner condition is transported in both directions.", DescribeRole.Theorem),
            Node("blockQuotient_fiber_card", "Equal-sized retained fibers", Cardinality(),
                "Fix a quotient in the unit chair. The Euclidean remainders can range independently "
                + "over the three intervals from zero to h exclusive. Recombining the fixed quotient "
                + "and the remainders gives each fine cell once.", DescribeRole.Theorem),
            Node("blockQuotient_recovery", "Total cardinality and exact image", Recovery(),
                "The seven choices of coarse cell and the three remainders give the full chair. "
                + "Each retained coarse cell has a nonempty fiber, and no other quotient occurs.",
                DescribeRole.Theorem))));

    private static DocumentBlock.Describe Node(string name, string title, Formula formula,
        string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create("bare-chair-quotient-" + name.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Points => F.Id("P");
    private static Formula Bind(Formula x, Formula type) => Seq(x, Sp, Colon, Sp, type);
    private static Formula All(Formula x, Formula type, Formula body) =>
        Seq(Forall, Sp, Open, Bind(x, type), Close, Comma, Sp, body);
    private static Formula EqTo(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Positive(Formula h) =>
        new Formula.Relation(D(0), FormulaRelationOperator.LessThan, h);
    private static Formula Quotient(Formula h, Formula p) => Call("blockQuotient", h, p);
    private static Formula Cell(Formula h, Formula p) => Call("cell", h, p);
    private static Formula Coordinate(Formula p, int n) =>
        new Formula.Subscript(p, D((byte)n));

    private static Formula Definition()
    {
        Formula h = F.Id("h"), p = F.Id("p");
        Formula Divide(int n) => Call("ediv", Coordinate(p, n), h);
        return All(h, Naturals, All(p, Points, EqTo(Quotient(h, p),
            Seq(Open, Divide(1), Comma, Sp, Divide(2), Comma, Sp, Divide(3), Close))));
    }

    private static Formula Membership()
    {
        Formula h = F.Id("h"), p = F.Id("p");
        return All(h, Naturals, All(p, Points, new Formula.Logic(Positive(h),
            FormulaLogicOperator.Implies, Seq(Open,
                new Formula.Logic(Cell(h, p), FormulaLogicOperator.Iff, Cell(D(1), Quotient(h, p))),
                Close))));
    }

    private static Formula SetOf(Formula point, Formula condition) =>
        Seq(OpenBrace, Bind(point, Points), Sp, Mid, Sp, condition, CloseBrace);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);

    private static Formula Cardinality()
    {
        Formula h = F.Id("h"), p = F.Id("p"), q = F.Id("q");
        Formula assumptions = And(Positive(h), Cell(D(1), q));
        Formula condition = And(Cell(h, p), EqTo(Quotient(h, p), q));
        Formula fiber = SetOf(p, condition);
        return All(h, Naturals, All(q, Points, new Formula.Logic(
            Seq(Open, assumptions, Close), FormulaLogicOperator.Implies,
            EqTo(Call("card", fiber), new Formula.Power(h, D(3))))));
    }

    private static Formula Recovery()
    {
        Formula h = F.Id("h"), p = F.Id("p"), q = F.Id("q");
        Formula total = EqTo(Call("card", SetOf(p, Cell(h, p))),
            Seq(D(7), Sp, Times, Sp, new Formula.Power(h, D(3))));
        Formula witness = Seq(Exists, Sp, Open, Bind(p, Points), Close, Comma, Sp,
            And(Cell(h, p), EqTo(Quotient(h, p), q)));
        Formula image = All(q, Points, new Formula.Logic(Cell(D(1), q), FormulaLogicOperator.Iff,
            Seq(Open, witness, Close)));
        return All(h, Naturals, new Formula.Logic(Positive(h), FormulaLogicOperator.Implies,
            Seq(Open, And(total, Seq(Open, image, Close)), Close)));
    }
}
