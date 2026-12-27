using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.CayleyDicksonNullity;

internal sealed class DoublingOrderDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Algebra/CayleyDicksonNullity/DoublingOrder.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The two usual orders of factors in the Cayley–Dickson doubling give isomorphic algebras with "
        + "matching basis vectors.",
        H("Two doubling conventions"),
        Blocks(
            Paragraph(
                Text("Let "),
                M(F.Id("F")),
                Text(" be a field and let "),
                M(F.Id("g"), Underscore, Grp(F.Id("t"))),
                Text(", for natural numbers "),
                M(F.Id("t")),
                Text(", be elements of "),
                M(F.Id("F")),
                Text(". The algebra "),
                M(F.Id("A"), Underscore, Grp(D(0))),
                Text(" is "),
                M(F.Id("F")),
                Text(" with the identity as conjugation. The algebra "),
                M(F.Id("A"), Underscore, Grp(F.Id("n"), Plus, D(1))),
                Text(" consists of the pairs of elements of "),
                M(F.Id("A"), Underscore, Grp(F.Id("n"))),
                Text(". Its product is "),
                M(
                    Open, F.Id("a"), Comma, Sp, F.Id("b"), Close, Open, F.Id("c"), Comma, Sp, F.Id("d"), Close, Sp,
                    Eq, Sp, Open, F.Id("a"), Sp, F.Id("c"), Sp, Plus, Sp, F.Id("g"), Underscore, Grp(F.Id("n")), Sp,
                    F.Id("d"), Caret, Grp(Star), Sp, F.Id("b"), Comma, Sp, F.Id("d"), Sp, F.Id("a"), Sp, Plus, Sp,
                    F.Id("b"), Sp, F.Id("c"), Caret, Grp(Star), Close),
                Text(" and its conjugation is "),
                M(
                    Open, F.Id("a"), Comma, Sp, F.Id("b"), Close, Caret, Grp(Star), Sp, Eq, Sp, Open, F.Id("a"),
                    Caret, Grp(Star), Comma, Sp, Minus, F.Id("b"), Close),
                Text(". The basis vectors of "),
                M(F.Id("A"), Underscore, Grp(F.Id("n"), Plus, D(1))),
                Text(" are "),
                M(Open, F.Id("e"), Underscore, Grp(F.Id("p")), Comma, Sp, D(0), Close),
                Text(" with index "),
                M(F.Id("p")),
                Text(" and "),
                M(Open, D(0), Comma, Sp, F.Id("e"), Underscore, Grp(F.Id("p")), Close),
                Text(" with index "),
                M(D(2), Caret, Grp(F.Id("n")), Sp, Plus, Sp, F.Id("p")),
                Text(", for "),
                M(F.Id("p"), Sp, Lt, Sp, D(2), Caret, Grp(F.Id("n"))),
                Text(". Thus "),
                M(F.Id("A"), Underscore, Grp(F.Id("n"))),
                Text(" has dimension "),
                M(D(2), Caret, Grp(F.Id("n"))),
                Text(". In the standard algebras every "),
                M(F.Id("g"), Underscore, Grp(F.Id("t"))),
                Text(" is "),
                M(Minus, D(1)),
                Text(". Over the real numbers they are the real numbers, the complex numbers, the "
                    + "quaternions, the octonions, the sedenions and so on.")),
            Paragraph(
                Text("Many texts use the other order of factors, "),
                M(
                    Open, F.Id("a"), Comma, Sp, F.Id("b"), Close, Open, F.Id("c"), Comma, Sp, F.Id("d"), Close, Sp,
                    Eq, Sp, Open, F.Id("a"), Sp, F.Id("c"), Sp, Plus, Sp, F.Id("g"), Underscore, Grp(F.Id("n")), Sp,
                    F.Id("d"), Sp, F.Id("b"), Caret, Grp(Star), Comma, Sp, F.Id("a"), Caret, Grp(Star), Sp, F.Id("d"),
                    Sp, Plus, Sp, F.Id("c"), Sp, F.Id("b"), Close),
                Text(". Multiplication tables in the two conventions differ by signs. The theorem below "
                    + "gives an explicit reason why results about ranks, zero divisors and norms do not "
                    + "depend on the choice.")),
            Definition("altMul", "The other product", AltMulFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("On "),
                    M(F.Id("A"), Underscore, Grp(D(0)), Sp, Eq, Sp, F.Id("F")),
                    Text(" it is the product of the field. The conjugation is the same as before."))),
            Theorem("exists_doubling_equiv", "The two products are isomorphic", ExistsDoublingEquivFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The point stands for the other product. No condition is imposed on the field or on "
                        + "the parameters, which may vanish.")),
                Paragraph(
                    Text("Given such a map "),
                    M(Phi),
                    Text(" on "),
                    M(F.Id("A"), Underscore, Grp(F.Id("n"))),
                    Text(", the map on "),
                    M(F.Id("A"), Underscore, Grp(F.Id("n"), Plus, D(1))),
                    Text(" is "),
                    M(
                        Open, F.Id("a"), Comma, Sp, F.Id("b"), Close, Sp, Mapsto, Sp, Open, Phi, Open, F.Id("a"),
                        Close, Comma, Sp, Phi, Open, F.Id("b"), Close, Caret, Grp(Star), Close),
                    Text(". Because "),
                    M(Phi),
                    Text(" respects products and conjugation, the second component "),
                    M(F.Id("d"), Sp, F.Id("a"), Sp, Plus, Sp, F.Id("b"), Sp, F.Id("c"), Caret, Grp(Star)),
                    Text(" becomes "),
                    M(
                        Phi, Open, F.Id("a"), Close, Caret, Grp(Star), Sp, Cdot, Sp, Phi, Open, F.Id("d"), Close,
                        Caret, Grp(Star), Sp, Plus, Sp, Phi, Open, F.Id("c"), Close, Sp, Cdot, Sp, Phi, Open,
                        F.Id("b"), Close, Caret, Grp(Star)),
                    Text(", which is the second component of the other product. The first component is "
                        + "checked in the same way."))))));

    private static DocumentBlock Theorem(
        string name, string title, Formula formula, AssessedProvenance provenance, params DocumentBlock[] text) =>
        Describe.Lean(DescribeId.Create(Slug(name)), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(Disp(formula)), provenance, Blocks(text), DescribeRole.Theorem);

    private static DocumentBlock Definition(
        string name, string title, Formula formula, AssessedProvenance provenance, params DocumentBlock[] text) =>
        Describe.Lean(DescribeId.Create(Slug(name)), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(Disp(formula)), provenance, Blocks(text), DescribeRole.Definition);

    private static Inline M(params Formula[] items) => Math(In(Seq(items)));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static string Slug(string name) => "cd-doubling-order-" + name.Replace('_', '-').ToLowerInvariant();

    private static Formula AltMulFormula() => Seq(
            Forall, Sp, F.Id("n"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp, Forall, Sp,
            F.Id("a"), Comma, Sp, F.Id("b"), Comma, Sp, F.Id("c"), Comma, Sp, F.Id("d"), Sp, InMacro, Sp, F.Id("A"),
            Underscore, Grp(F.Id("n")), Comma, Sp, Quad, Sp, Open, F.Id("a"), Comma, Sp, F.Id("b"), Close, Sp, Cdot,
            Sp, Open, F.Id("c"), Comma, Sp, F.Id("d"), Close, Sp, Eq, Sp, Open, F.Id("a"), Sp, Cdot, Sp, F.Id("c"),
            Sp, Plus, Sp, F.Id("g"), Underscore, Grp(F.Id("n")), Sp, Open, F.Id("d"), Sp, Cdot, Sp, F.Id("b"), Caret,
            Grp(Star), Close, Comma, Sp, F.Id("a"), Caret, Grp(Star), Sp, Cdot, Sp, F.Id("d"), Sp, Plus, Sp,
            F.Id("c"), Sp, Cdot, Sp, F.Id("b"), Close);

    private static Formula ExistsDoublingEquivFormula() => Seq(
            Forall, Sp, F.Id("g"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Sp, To, Sp, F.Id("F"), Comma, Sp, Quad, Sp,
            Forall, Sp, F.Id("n"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp, Exists, Sp, Phi, Sp,
            Colon, Sp, F.Id("A"), Underscore, Grp(F.Id("n")), Sp, To, Sp, F.Id("A"), Underscore, Grp(F.Id("n")), Sp,
            Op("linear"), Sp, Op("and"), Sp, Op("bijective"), Comma, Sp, Quad, Sp, Open, Forall, Sp, F.Id("x"), Comma,
            Sp, F.Id("y"), Sp, InMacro, Sp, F.Id("A"), Underscore, Grp(F.Id("n")), Comma, Sp, Quad, Sp, Phi, Open,
            F.Id("x"), Sp, F.Id("y"), Close, Sp, Eq, Sp, Phi, Open, F.Id("x"), Close, Sp, Cdot, Sp, Phi, Open,
            F.Id("y"), Close, Close, Sp, Land, Sp, Open, Forall, Sp, F.Id("x"), Sp, InMacro, Sp, F.Id("A"),
            Underscore, Grp(F.Id("n")), Comma, Sp, Quad, Sp, Phi, Open, F.Id("x"), Caret, Grp(Star), Close, Sp, Eq,
            Sp, Phi, Open, F.Id("x"), Close, Caret, Grp(Star), Close, Sp, Land, Sp, Phi, Open, D(1), Close, Sp, Eq,
            Sp, D(1), Sp, Land, Sp, Open, Forall, Sp, F.Id("a"), Sp, Lt, Sp, D(2), Caret, Grp(F.Id("n")), Comma, Sp,
            Quad, Sp, Phi, Open, F.Id("e"), Underscore, Grp(F.Id("a")), Close, Sp, Eq, Sp, F.Id("e"), Underscore,
            Grp(F.Id("a")), Sp, Lor, Sp, Phi, Open, F.Id("e"), Underscore, Grp(F.Id("a")), Close, Sp, Eq, Sp, Minus,
            Sp, F.Id("e"), Underscore, Grp(F.Id("a")), Close);
}
