using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.CayleyDicksonNullity;

internal sealed class SingularValuesDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Algebra/CayleyDicksonNullity/SingularValues.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Singular values and multiplicities of left multiplication by a combination of two basis vectors in "
        + "the standard real Cayley–Dickson algebras.",
        H("Singular values of a two-term left multiplication"),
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
                Text("Take "),
                M(F.Id("F"), Sp, Eq, Sp, Mathbb, Grp(F.Id("R"))),
                Text(" and the standard algebra "),
                M(F.Id("A"), Underscore, Grp(F.Id("n"))),
                Text(", and declare the basis "),
                M(F.Id("e"), Underscore, Grp(D(0))),
                Text(" to "),
                M(F.Id("e"), Underscore, Grp(D(2), Caret, Grp(F.Id("n")), Minus, D(1))),
                Text(" orthonormal. In the complex numbers, quaternions and octonions, left multiplication "
                    + "by "),
                M(F.Id("x")),
                Text(" stretches all lengths by the length of "),
                M(F.Id("x")),
                Text(". From dimension "),
                M(D(1, 6)),
                Text(" on, different directions can be stretched differently, and the singular values "
                    + "measure by how much.")),
            Definition("leftSingularValues", "Singular values of left multiplication", LeftSingularValuesFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The numbers "),
                    M(SigmaLower, Underscore, Grp(F.Id("i")), Open, F.Id("v"), Close),
                    Text(" for "),
                    M(F.Id("i"), Sp, Lt, Sp, D(2), Caret, Grp(F.Id("n"))),
                    Text(" are the singular values, listed in decreasing order and with multiplicity, of the "
                        + "matrix of "),
                    M(F.Id("x"), Sp, Mapsto, Sp, F.Id("v"), Sp, F.Id("x")),
                    Text(" in the orthonormal basis. They are the square roots of the eigenvalues of the "
                        + "matrix multiplied from the left by its transpose. For "),
                    M(F.Id("i"), Sp, Geq, Sp, D(2), Caret, Grp(F.Id("n"))),
                    Text(" the number "),
                    M(SigmaLower, Underscore, Grp(F.Id("i")), Open, F.Id("v"), Close),
                    Text(" is zero."))),
            Theorem("singularValues_two_term", "The three singular values", SingularValuesTwoTermFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The largest and the smallest value occur "),
                    M(Nu, Underscore, Grp(F.Id("n")), Open, F.Id("a"), Comma, Sp, F.Id("b"), Close),
                    Text(" times each, and the length "),
                    M(Sqrt, Grp(Alpha, Caret, Grp(D(2)), Sp, Plus, Sp, Beta, Caret, Grp(D(2)))),
                    Text(" of the element occurs "),
                    M(
                        D(2), Caret, Grp(F.Id("n")), Sp, Minus, Sp, D(2), Sp, Nu, Underscore, Grp(F.Id("n")), Open,
                        F.Id("a"), Comma, Sp, F.Id("b"), Close),
                    Text(" times. Consequently the element is a zero divisor exactly when "),
                    M(Lvert, Sp, Alpha, Sp, Rvert, Sp, Eq, Sp, Lvert, Sp, Beta, Sp, Rvert),
                    Text(" and "),
                    M(Nu, Underscore, Grp(F.Id("n")), Open, F.Id("a"), Comma, Sp, F.Id("b"), Close, Sp, Gt, Sp, D(0)),
                    Text(", or when it is zero.")),
                Paragraph(
                    Text("Let "),
                    M(F.Id("L")),
                    Text(" be the operator and "),
                    M(F.Id("L"), Caret, Grp(Star)),
                    Text(" its adjoint. On the plane of "),
                    M(F.Id("e"), Underscore, Grp(F.Id("k"))),
                    Text(" and "),
                    M(F.Id("e"), Underscore, Grp(F.Id("k"), Apos)),
                    Text(" with "),
                    M(
                        F.Id("k"), Apos, Sp, Eq, Sp, Op("xor"), Open, F.Id("k"), Comma, Sp, Op("xor"), Open,
                        F.Id("a"), Comma, Sp, F.Id("b"), Close, Close),
                    Text(", the operator "),
                    M(F.Id("L"), Caret, Grp(Star), Sp, F.Id("L")),
                    Text(" has diagonal entries "),
                    M(Alpha, Caret, Grp(D(2)), Sp, Plus, Sp, Beta, Caret, Grp(D(2))),
                    Text(" and an off-diagonal entry that is "),
                    M(D(2), Sp, Alpha, Sp, Beta),
                    Text(", "),
                    M(Minus, Sp, D(2), Sp, Alpha, Sp, Beta),
                    Text(" or zero. It is nonzero exactly for the planes counted by "),
                    Ref("D5/S3/Algebra/CayleyDicksonNullity/PlaneSigns.card_sign_agreement"),
                    Text(". These planes contribute the eigenvalues "),
                    M(
                        Open, Lvert, Sp, Alpha, Sp, Rvert, Sp, Plus, Sp, Lvert, Sp, Beta, Sp, Rvert, Close, Caret,
                        Grp(D(2))),
                    Text(" and "),
                    M(
                        Open, Lvert, Sp, Alpha, Sp, Rvert, Sp, Minus, Sp, Lvert, Sp, Beta, Sp, Rvert, Close, Caret,
                        Grp(D(2))),
                    Text(" once each.")),
                Paragraph(
                    Text("The indices must be distinct. For "),
                    M(F.Id("a"), Sp, Eq, Sp, F.Id("b")),
                    Text(" and "),
                    M(Alpha, Sp, Eq, Sp, Beta, Sp, Eq, Sp, D(1)),
                    Text(" the element is "),
                    M(D(2), Sp, F.Id("e"), Underscore, Grp(F.Id("a"))),
                    Text(", and every singular value is "),
                    M(D(2)),
                    Text(". The formula would give "),
                    M(Sqrt, Grp(D(2))),
                    Text(", since "),
                    M(Nu, Underscore, Grp(F.Id("n")), Open, F.Id("a"), Comma, Sp, F.Id("a"), Close, Sp, Eq, Sp, D(0)),
                    Text("."))))));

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

    private static string Slug(string name) => "cd-singular-values-" + name.Replace('_', '-').ToLowerInvariant();

    private static Formula LeftSingularValuesFormula() => Seq(
            Forall, Sp, F.Id("n"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp, Forall, Sp,
            F.Id("v"), Sp, InMacro, Sp, F.Id("A"), Underscore, Grp(F.Id("n")), Comma, Sp, Quad, Sp, Forall, Sp,
            F.Id("i"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp, SigmaLower, Underscore,
            Grp(F.Id("i")), Open, F.Id("v"), Close, Sp, Eq, Sp, Op("singularValue"), Underscore, Grp(F.Id("i")), Open,
            F.Id("x"), Sp, Mapsto, Sp, F.Id("v"), Sp, F.Id("x"), Close);

    private static Formula SingularValuesTwoTermFormula() => Seq(
            Forall, Sp, F.Id("n"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp, Forall, Sp,
            F.Id("a"), Comma, Sp, F.Id("b"), Sp, Lt, Sp, D(2), Caret, Grp(F.Id("n")), Comma, Sp, Quad, Sp, Forall, Sp,
            Alpha, Comma, Sp, Beta, Sp, InMacro, Sp, Mathbb, Grp(F.Id("R")), Comma, Sp, Quad, Sp, F.Id("a"), Sp, Neq,
            Sp, F.Id("b"), Sp, Implies, Sp, D(2), Sp, Nu, Underscore, Grp(F.Id("n")), Open, F.Id("a"), Comma, Sp,
            F.Id("b"), Close, Sp, Leq, Sp, D(2), Caret, Grp(F.Id("n")), Sp, Land, Sp, Open, Forall, Sp, F.Id("i"), Sp,
            Lt, Sp, Nu, Underscore, Grp(F.Id("n")), Open, F.Id("a"), Comma, Sp, F.Id("b"), Close, Comma, Sp, Quad, Sp,
            SigmaLower, Underscore, Grp(F.Id("i")), Open, F.Id("v"), Close, Sp, Eq, Sp, Lvert, Sp, Alpha, Sp, Rvert,
            Sp, Plus, Sp, Lvert, Sp, Beta, Sp, Rvert, Close, Sp, Land, Sp, Open, Forall, Sp, F.Id("i"), Comma, Sp,
            Quad, Sp, Nu, Underscore, Grp(F.Id("n")), Open, F.Id("a"), Comma, Sp, F.Id("b"), Close, Sp, Leq, Sp,
            F.Id("i"), Sp, Lt, Sp, D(2), Caret, Grp(F.Id("n")), Sp, Minus, Sp, Nu, Underscore, Grp(F.Id("n")), Open,
            F.Id("a"), Comma, Sp, F.Id("b"), Close, Sp, Implies, Sp, SigmaLower, Underscore, Grp(F.Id("i")), Open,
            F.Id("v"), Close, Sp, Eq, Sp, Sqrt, Grp(Alpha, Caret, Grp(D(2)), Sp, Plus, Sp, Beta, Caret, Grp(D(2))),
            Close, Sp, Land, Sp, Open, Forall, Sp, F.Id("i"), Comma, Sp, Quad, Sp, D(2), Caret, Grp(F.Id("n")), Sp,
            Minus, Sp, Nu, Underscore, Grp(F.Id("n")), Open, F.Id("a"), Comma, Sp, F.Id("b"), Close, Sp, Leq, Sp,
            F.Id("i"), Sp, Lt, Sp, D(2), Caret, Grp(F.Id("n")), Sp, Implies, Sp, SigmaLower, Underscore,
            Grp(F.Id("i")), Open, F.Id("v"), Close, Sp, Eq, Sp, Lvert, Sp, Lvert, Sp, Alpha, Sp, Rvert, Sp, Minus, Sp,
            Lvert, Sp, Beta, Sp, Rvert, Sp, Rvert, Close, Sp, Quad, Sp, Open, F.Id("v"), Sp, Eq, Sp, Alpha, Sp,
            F.Id("e"), Underscore, Grp(F.Id("a")), Sp, Plus, Sp, Beta, Sp, F.Id("e"), Underscore, Grp(F.Id("b")),
            Close);
}
