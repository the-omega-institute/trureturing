using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.CayleyDicksonNullity;

internal sealed class TwoTermRankDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Algebra/CayleyDicksonNullity/TwoTermRank.";
    private static readonly LibraryNoteRef Zhilina =
        LibraryNoteRef.Create("D5/L/Algebra/zhilina2021orthogonalitygraphs");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact nullity of multiplication by a combination of two basis vectors in every Cayley–Dickson "
        + "algebra over a field of characteristic other than two.",
        H("Multiplication by a combination of two basis vectors"),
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
                Text("Two indices are independent, written "),
                M(Op("I"), Open, F.Id("a"), Comma, Sp, F.Id("b"), Close),
                Text(", when they are distinct and both nonzero. The integer "),
                M(Nu, Underscore, Grp(F.Id("n")), Open, F.Id("a"), Comma, Sp, F.Id("b"), Close),
                Text(" is defined by halving. At level zero it is zero. At level "),
                M(F.Id("n"), Sp, Plus, Sp, D(1)),
                Text(" put "),
                M(F.Id("h"), Sp, Eq, Sp, D(2), Caret, Grp(F.Id("n"))),
                Text(" and reduce both indices modulo "),
                M(F.Id("h")),
                Text(". If the indices lie in the same half of the interval from "),
                M(D(0)),
                Text(" to "),
                M(D(2), Sp, F.Id("h"), Sp, Minus, Sp, D(1)),
                Text(", the value is twice the value of the residues at level "),
                M(F.Id("n")),
                Text(". If they lie in opposite halves and the residues are independent, it is "),
                M(F.Id("h"), Sp, Minus, Sp, D(4)),
                Text(" minus twice that value. It is zero in the remaining case.")),
            Paragraph(
                Text("In the real quaternions and octonions every nonzero element is invertible. From "
                    + "dimension "),
                M(D(1, 6)),
                Text(" on there are nonzero elements with a product equal to zero, and the simplest ones are "
                    + "sums of two basis vectors. The theorems below give the dimension of the space "
                    + "annihilated by multiplication by any combination "),
                M(
                    Alpha, Sp, F.Id("e"), Underscore, Grp(F.Id("a")), Sp, Plus, Sp, Beta, Sp, F.Id("e"), Underscore,
                    Grp(F.Id("b"))),
                Text(". The norm of "),
                M(F.Id("e"), Underscore, Grp(F.Id("a"))),
                Text(" is "),
                M(
                    F.Id("N"), Open, F.Id("a"), Close, Sp, Eq, Sp, F.Id("e"), Underscore, Grp(F.Id("a")), Sp,
                    F.Id("e"), Underscore, Grp(F.Id("a")), Caret, Grp(Star)),
                Text(", a product of the numbers "),
                M(Minus, Sp, F.Id("g"), Underscore, Grp(F.Id("t"))),
                Text(".")),
            Definition("IsMulBy", "The four multiplications by an element", IsMulByFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The point denotes the product of the other doubling convention, "),
                    M(
                        Open, F.Id("a"), Comma, Sp, F.Id("b"), Close, Sp, Cdot, Sp, Open, F.Id("c"), Comma, Sp,
                        F.Id("d"), Close, Sp, Eq, Sp, Open, F.Id("a"), Sp, Cdot, Sp, F.Id("c"), Sp, Plus, Sp,
                        F.Id("g"), Underscore, Grp(F.Id("n")), Sp, Open, F.Id("d"), Sp, Cdot, Sp, F.Id("b"), Caret,
                        Grp(Star), Close, Comma, Sp, F.Id("a"), Caret, Grp(Star), Sp, Cdot, Sp, F.Id("d"), Sp, Plus,
                        Sp, F.Id("c"), Sp, Cdot, Sp, F.Id("b"), Close),
                    Text("."))),
            Theorem("finrank_ker_two_term", "Nullity for arbitrary parameters and coefficients", FinrankKerTwoTermFormula(), AssessedProvenance.FromRepo(Zhilina),
                Paragraph(
                    Text("The map "),
                    M(F.Id("L")),
                    Text(" is left or right multiplication by "),
                    M(F.Id("v")),
                    Text(", for either of the two doubling conventions. The answer depends on the field and "
                        + "on the parameters only through the comparison of the two scaled norms.")),
                Paragraph(
                    Text("For left multiplication, the equation "),
                    M(F.Id("v"), Sp, F.Id("x"), Sp, Eq, Sp, D(0)),
                    Text(" couples the coordinate of "),
                    M(F.Id("x")),
                    Text(" at "),
                    M(F.Id("k")),
                    Text(" with the coordinate at "),
                    M(
                        Op("xor"), Open, F.Id("k"), Comma, Sp, Op("xor"), Open, F.Id("a"), Comma, Sp, F.Id("b"),
                        Close, Close),
                    Text(". This is a linear system coupled in pairs. The determinant of a pair vanishes "
                        + "exactly when "),
                    M(Alpha, Caret, Grp(D(2)), Sp, F.Id("N"), Open, F.Id("a"), Close),
                    Text(" equals "),
                    M(Beta, Caret, Grp(D(2)), Sp, F.Id("N"), Open, F.Id("b"), Close),
                    Text(" up to the sign which compares four structure signs, and "),
                    Ref("D5/S3/Algebra/CayleyDicksonNullity/PlaneSigns.card_sign_agreement"),
                    Text(" counts the pairs with each sign. Conjugation exchanges left and right "
                        + "multiplication and changes "),
                    M(F.Id("v")),
                    Text(" only by signs of its two terms. The isomorphism in "),
                    Ref("D5/S3/Algebra/CayleyDicksonNullity/DoublingOrder.exists_doubling_equiv"),
                    Text(" transfers the result to the other product.")),
                Paragraph(
                    Text("The hypothesis on the characteristic cannot be dropped. In characteristic two "
                        + "equal and opposite scaled norms are the same condition, while the two stated "
                        + "nullities differ in general.")),
                Paragraph(
                    Text("The parameters must not vanish. For "),
                    M(F.Id("n"), Sp, Eq, Sp, D(1)),
                    Text(" and "),
                    M(F.Id("g"), Underscore, Grp(D(0)), Sp, Eq, Sp, D(0)),
                    Text(" the element "),
                    M(F.Id("e"), Underscore, Grp(D(1))),
                    Text(", with "),
                    M(F.Id("a"), Sp, Eq, Sp, D(0)),
                    Text(", "),
                    M(F.Id("b"), Sp, Eq, Sp, D(1)),
                    Text(", "),
                    M(Alpha, Sp, Eq, Sp, D(0)),
                    Text(" and "),
                    M(Beta, Sp, Eq, Sp, D(1)),
                    Text(", satisfies "),
                    M(F.Id("e"), Underscore, Grp(D(1)), Sp, F.Id("e"), Underscore, Grp(D(1)), Sp, Eq, Sp, D(0)),
                    Text(", so its nullity is "),
                    M(D(1)),
                    Text(". Both scaled norms are "),
                    M(D(0)),
                    Text(" and "),
                    M(Nu, Underscore, Grp(D(1)), Open, D(0), Comma, Sp, D(1), Close, Sp, Eq, Sp, D(0)),
                    Text(".")),
                Paragraph(
                    Text("The indices must be distinct and one coefficient must be nonzero. If "),
                    M(Alpha, Sp, Eq, Sp, Beta, Sp, Eq, Sp, D(0)),
                    Text(", or if "),
                    M(F.Id("a"), Sp, Eq, Sp, F.Id("b")),
                    Text(" and "),
                    M(Beta, Sp, Eq, Sp, Minus, Sp, Alpha),
                    Text(", then "),
                    M(F.Id("v"), Sp, Eq, Sp, D(0)),
                    Text(" and the kernel is the whole algebra. In both cases the scaled norms are equal, "
                        + "and for "),
                    M(F.Id("a"), Sp, Eq, Sp, F.Id("b")),
                    Text(" the integer "),
                    M(Nu, Underscore, Grp(F.Id("n")), Open, F.Id("a"), Comma, Sp, F.Id("a"), Close),
                    Text(" is "),
                    M(D(0)),
                    Text("."))),
            Theorem("finrank_ker_standard", "Nullity in the standard algebras", FinrankKerStandardFormula(), AssessedProvenance.FromRepo(Zhilina),
                Paragraph(
                    Text("All norms are "),
                    M(D(1)),
                    Text(" in the standard algebra, so the first alternative of the general theorem applies "
                        + "to both signs.")),
                Paragraph(
                    Text("For "),
                    M(F.Id("n"), Sp, Eq, Sp, D(4)),
                    Text(" and the element "),
                    M(F.Id("e"), Underscore, Grp(D(1)), Sp, Plus, Sp, F.Id("e"), Underscore, Grp(D(1, 0))),
                    Text(" the nullity is "),
                    M(D(8), Sp, Minus, Sp, D(4), Sp, Minus, Sp, D(0), Sp, Eq, Sp, D(4)),
                    Text(". The rational cases with one index in each half of the octonions and of the "
                        + "sedenions are "),
                    Ref("D5/S3/Algebra/CayleyDicksonLeftRank.octonion_rank"),
                    Text(" and "),
                    Ref("D5/S3/Algebra/CayleyDicksonLeftRank.sedenion_rank"),
                    Text(". For opposite halves at an arbitrary level, "),
                    Ref("D5/S3/Algebra/CayleyDicksonCrossHalfRank.leftSum_rank"),
                    Text(" expresses the rational rank through a number of nonzero determinants and leaves "
                        + "that number in this form. The present theorem gives its value and covers pairs in "
                        + "the same half and other fields.")),
                Paragraph(
                    Text("Over the real numbers, Zhilina describes recursively which sums and differences of "
                        + "two basis vectors annihilate a given one. The number of these partners, counted up "
                        + "to sign, equals the nullity here. The paper states no closed formula and no rank."))))));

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

    private static string Slug(string name) => "cd-two-term-rank-" + name.Replace('_', '-').ToLowerInvariant();

    private static Formula IsMulByFormula() => Seq(
            Forall, Sp, F.Id("n"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp, Forall, Sp,
            F.Id("v"), Sp, InMacro, Sp, F.Id("A"), Underscore, Grp(F.Id("n")), Comma, Sp, Quad, Sp, Forall, Sp,
            F.Id("L"), Sp, Colon, Sp, F.Id("A"), Underscore, Grp(F.Id("n")), Sp, To, Sp, F.Id("A"), Underscore,
            Grp(F.Id("n")), Sp, Op("linear"), Comma, Sp, Quad, Sp, Op("M"), Open, F.Id("v"), Comma, Sp, F.Id("L"),
            Close, Sp, Iff, Sp, F.Id("L"), Sp, InMacro, Sp, OpenBrace, Sp, F.Id("x"), Sp, Mapsto, Sp, F.Id("v"), Sp,
            F.Id("x"), Comma, Sp, Quad, Sp, F.Id("x"), Sp, Mapsto, Sp, F.Id("x"), Sp, F.Id("v"), Comma, Sp, Quad, Sp,
            F.Id("x"), Sp, Mapsto, Sp, F.Id("v"), Sp, Cdot, Sp, F.Id("x"), Comma, Sp, Quad, Sp, F.Id("x"), Sp, Mapsto,
            Sp, F.Id("x"), Sp, Cdot, Sp, F.Id("v"), Sp, CloseBrace);

    private static Formula FinrankKerTwoTermFormula() => Seq(
            Forall, Sp, F.Id("g"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Sp, To, Sp, F.Id("F"), Comma, Sp, Quad, Sp,
            Forall, Sp, F.Id("n"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp, Forall, Sp,
            F.Id("a"), Comma, Sp, F.Id("b"), Sp, Lt, Sp, D(2), Caret, Grp(F.Id("n")), Comma, Sp, Quad, Sp, Forall, Sp,
            Alpha, Comma, Sp, Beta, Sp, InMacro, Sp, F.Id("F"), Comma, Sp, Quad, Sp, D(2), Sp, Neq, Sp, D(0), Sp,
            Op("in"), Sp, F.Id("F"), Sp, Land, Sp, Open, Forall, Sp, F.Id("t"), Sp, Lt, Sp, F.Id("n"), Comma, Sp,
            Quad, Sp, F.Id("g"), Underscore, Grp(F.Id("t")), Sp, Neq, Sp, D(0), Close, Sp, Land, Sp, F.Id("a"), Sp,
            Neq, Sp, F.Id("b"), Sp, Land, Sp, Open, Alpha, Sp, Neq, Sp, D(0), Sp, Lor, Sp, Beta, Sp, Neq, Sp, D(0),
            Close, Sp, Implies, Sp, Forall, Sp, F.Id("L"), Sp, InMacro, Sp, OpenBrace, Sp, F.Id("x"), Sp, Mapsto, Sp,
            F.Id("v"), Sp, F.Id("x"), Comma, Sp, Quad, Sp, F.Id("x"), Sp, Mapsto, Sp, F.Id("x"), Sp, F.Id("v"), Comma,
            Sp, Quad, Sp, F.Id("x"), Sp, Mapsto, Sp, F.Id("v"), Sp, Cdot, Sp, F.Id("x"), Comma, Sp, Quad, Sp,
            F.Id("x"), Sp, Mapsto, Sp, F.Id("x"), Sp, Cdot, Sp, F.Id("v"), Sp, CloseBrace, Comma, Sp, Quad, Sp, Open,
            Alpha, Caret, Grp(D(2)), Sp, F.Id("N"), Open, F.Id("a"), Close, Sp, Eq, Sp, Beta, Caret, Grp(D(2)), Sp,
            F.Id("N"), Open, F.Id("b"), Close, Sp, Implies, Sp, Op("dim"), Sp, Ker, Sp, F.Id("L"), Sp, Eq, Sp, Nu,
            Underscore, Grp(F.Id("n")), Open, F.Id("a"), Comma, Sp, F.Id("b"), Close, Close, Sp, Land, Sp, Open,
            Alpha, Caret, Grp(D(2)), Sp, F.Id("N"), Open, F.Id("a"), Close, Sp, Eq, Sp, Minus, Sp, Beta, Caret,
            Grp(D(2)), Sp, F.Id("N"), Open, F.Id("b"), Close, Sp, Implies, Sp, Op("dim"), Sp, Ker, Sp, F.Id("L"), Sp,
            Plus, Sp, Nu, Underscore, Grp(F.Id("n")), Open, F.Id("a"), Comma, Sp, F.Id("b"), Close, Sp, Eq, Sp, D(2),
            Caret, Grp(F.Id("n"), Minus, D(1)), Close, Sp, Land, Sp, Open, Alpha, Caret, Grp(D(2)), Sp, F.Id("N"),
            Open, F.Id("a"), Close, Sp, Neq, Sp, Beta, Caret, Grp(D(2)), Sp, F.Id("N"), Open, F.Id("b"), Close, Sp,
            Land, Sp, Alpha, Caret, Grp(D(2)), Sp, F.Id("N"), Open, F.Id("a"), Close, Sp, Neq, Sp, Minus, Sp, Beta,
            Caret, Grp(D(2)), Sp, F.Id("N"), Open, F.Id("b"), Close, Sp, Implies, Sp, Op("dim"), Sp, Ker, Sp,
            F.Id("L"), Sp, Eq, Sp, D(0), Close, Sp, Quad, Sp, Open, F.Id("v"), Sp, Eq, Sp, Alpha, Sp, F.Id("e"),
            Underscore, Grp(F.Id("a")), Sp, Plus, Sp, Beta, Sp, F.Id("e"), Underscore, Grp(F.Id("b")), Close);

    private static Formula FinrankKerStandardFormula() => Seq(
            Forall, Sp, F.Id("F"), Sp, Op("field"), Comma, Sp, D(2), Sp, Neq, Sp, D(0), Sp, Op("in"), Sp, F.Id("F"),
            Comma, Sp, Quad, Sp, Forall, Sp, F.Id("n"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp,
            Forall, Sp, F.Id("a"), Comma, Sp, F.Id("b"), Sp, Lt, Sp, D(2), Caret, Grp(F.Id("n")), Comma, Sp, Quad, Sp,
            Forall, Sp, F.Id("s"), Sp, InMacro, Sp, OpenBrace, Sp, D(1), Comma, Sp, Minus, D(1), Sp, CloseBrace,
            Comma, Sp, Quad, Sp, F.Id("a"), Sp, Neq, Sp, F.Id("b"), Sp, Implies, Sp, Op("dim"), Sp, OpenBrace, Sp,
            F.Id("x"), Sp, InMacro, Sp, F.Id("A"), Underscore, Grp(F.Id("n")), Sp, Mid, Sp, Open, F.Id("e"),
            Underscore, Grp(F.Id("a")), Sp, Plus, Sp, F.Id("s"), Sp, F.Id("e"), Underscore, Grp(F.Id("b")), Close, Sp,
            F.Id("x"), Sp, Eq, Sp, D(0), Sp, CloseBrace, Sp, Eq, Sp, Nu, Underscore, Grp(F.Id("n")), Open, F.Id("a"),
            Comma, Sp, F.Id("b"), Close, Sp, Land, Sp, Op("dim"), Sp, OpenBrace, Sp, F.Id("x"), Sp, InMacro, Sp,
            F.Id("A"), Underscore, Grp(F.Id("n")), Sp, Mid, Sp, F.Id("x"), Sp, Open, F.Id("e"), Underscore,
            Grp(F.Id("a")), Sp, Plus, Sp, F.Id("s"), Sp, F.Id("e"), Underscore, Grp(F.Id("b")), Close, Sp, Eq, Sp,
            D(0), Sp, CloseBrace, Sp, Eq, Sp, Nu, Underscore, Grp(F.Id("n")), Open, F.Id("a"), Comma, Sp, F.Id("b"),
            Close);
}
