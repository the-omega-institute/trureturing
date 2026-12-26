using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.CayleyDicksonNullity;

internal sealed class PlaneSignsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Algebra/CayleyDicksonNullity/PlaneSigns.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The nullity integer counts sign agreements of two basis vectors and failures of associativity one "
        + "level lower.",
        H("Sign agreements and associators of basis vectors"),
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
                Text("Indices are natural numbers written in binary. The digit of "),
                M(F.Id("a")),
                Text(" at the position of value "),
                M(D(2), Caret, Grp(F.Id("t"))),
                Text(" is "),
                M(Op("bit"), Underscore, Grp(F.Id("t")), Open, F.Id("a"), Close),
                Text(", and "),
                M(Op("xor"), Open, F.Id("a"), Comma, Sp, F.Id("b"), Close),
                Text(" is the number whose digits are the sums modulo two of the digits of "),
                M(F.Id("a")),
                Text(" and "),
                M(F.Id("b")),
                Text(".")),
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
                Text("In the standard algebra "),
                M(
                    F.Id("e"), Underscore, Grp(F.Id("a")), Sp, F.Id("e"), Underscore, Grp(F.Id("k")), Sp, Eq, Sp,
                    SigmaLower, Underscore, Grp(F.Id("n")), Open, F.Id("a"), Comma, Sp, F.Id("k"), Close, Sp,
                    F.Id("e"), Underscore, Grp(Op("xor"), Open, F.Id("a"), Comma, Sp, F.Id("k"), Close)),
                Text(" with a sign "),
                M(SigmaLower, Underscore, Grp(F.Id("n")), Open, F.Id("a"), Comma, Sp, F.Id("k"), Close),
                Text(". Put "),
                M(
                    F.Id("k"), Apos, Sp, Eq, Sp, Op("xor"), Open, F.Id("k"), Comma, Sp, Op("xor"), Open, F.Id("a"),
                    Comma, Sp, F.Id("b"), Close, Close),
                Text(". The products "),
                M(F.Id("e"), Underscore, Grp(F.Id("a")), Sp, F.Id("e"), Underscore, Grp(F.Id("k"))),
                Text(" and "),
                M(F.Id("e"), Underscore, Grp(F.Id("b")), Sp, F.Id("e"), Underscore, Grp(F.Id("k"), Apos)),
                Text(" are multiples of the same basis vector, and so are "),
                M(F.Id("e"), Underscore, Grp(F.Id("a")), Sp, F.Id("e"), Underscore, Grp(F.Id("k"), Apos)),
                Text(" and "),
                M(F.Id("e"), Underscore, Grp(F.Id("b")), Sp, F.Id("e"), Underscore, Grp(F.Id("k"))),
                Text(". The operators of left multiplication by "),
                M(F.Id("e"), Underscore, Grp(F.Id("a"))),
                Text(" and by "),
                M(F.Id("e"), Underscore, Grp(F.Id("b"))),
                Text(" therefore map the plane of "),
                M(F.Id("e"), Underscore, Grp(F.Id("k")), Comma, Sp, F.Id("e"), Underscore, Grp(F.Id("k"), Apos)),
                Text(" to one common plane, and only four signs matter.")),
            Definition("Agree", "Sign agreement", AgreeFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("This compares the two maps on the plane of "),
                    M(F.Id("e"), Underscore, Grp(F.Id("k")), Comma, Sp, F.Id("e"), Underscore, Grp(F.Id("k"), Apos)),
                    Text(" through the products of their two signs."))),
            Definition("partner", "The partner of an index", PartnerFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("This is the index "),
                    M(F.Id("k"), Apos),
                    Text(" above. It is again below "),
                    M(D(2), Caret, Grp(F.Id("n"))),
                    Text("."))),
            Theorem("partner_involution", "Partners form pairs", PartnerInvolutionFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("For "),
                    M(F.Id("a"), Sp, Neq, Sp, F.Id("b")),
                    Text(" the "),
                    M(D(2), Caret, Grp(F.Id("n"))),
                    Text(" indices therefore split into "),
                    M(D(2), Caret, Grp(F.Id("n"), Minus, D(1))),
                    Text(" pairs, one for each plane. For "),
                    M(F.Id("a"), Sp, Eq, Sp, F.Id("b")),
                    Text(" every index is its own partner."))),
            Theorem("sign_cases", "The two values of a sign", SignCasesFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The recursive definition of "),
                    M(SigmaLower, Underscore, Grp(F.Id("n"))),
                    Text(" multiplies signs of the lower level by "),
                    M(D(1)),
                    Text(" or "),
                    M(Minus, D(1)),
                    Text(" and starts at "),
                    M(D(1)),
                    Text(". No bound on the indices is needed."))),
            Theorem("card_sign_agreement", "Counting sign agreements", CardSignAgreementFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The condition does not change when "),
                    M(F.Id("k")),
                    Text(" is replaced by its partner, so the set consists of "),
                    M(Nu, Underscore, Grp(F.Id("n")), Open, F.Id("a"), Comma, Sp, F.Id("b"), Close),
                    Text(" planes. For "),
                    M(F.Id("a"), Comma, Sp, F.Id("b")),
                    Text(" in the same half, both halves of the values of "),
                    M(F.Id("k")),
                    Text(" contribute the count of level "),
                    M(F.Id("n"), Sp, Minus, Sp, D(1)),
                    Text(". For "),
                    M(F.Id("a"), Sp, Eq, Sp, F.Id("i")),
                    Text(" and "),
                    M(F.Id("b"), Sp, Eq, Sp, D(2), Caret, Grp(F.Id("m")), Sp, Plus, Sp, F.Id("j")),
                    Text(" in opposite halves of level "),
                    M(F.Id("n"), Sp, Eq, Sp, F.Id("m"), Sp, Plus, Sp, D(1)),
                    Text(" with "),
                    M(F.Id("i")),
                    Text(" and "),
                    M(F.Id("j")),
                    Text(" independent, the comparison at "),
                    M(F.Id("k")),
                    Text(" in one half is the negation of the comparison at the corresponding index in the "
                        + "lower algebra, except at the four values "),
                    M(D(0)),
                    Text(", "),
                    M(F.Id("i")),
                    Text(", "),
                    M(F.Id("j")),
                    Text(" and "),
                    M(Op("xor"), Open, F.Id("i"), Comma, Sp, F.Id("j"), Close),
                    Text(". This produces "),
                    M(D(2), Caret, Grp(F.Id("m")), Sp, Minus, Sp, D(4)),
                    Text(" minus twice the lower value. If "),
                    M(F.Id("i")),
                    Text(" and "),
                    M(F.Id("j")),
                    Text(" are dependent, no value of "),
                    M(F.Id("k")),
                    Text(" gives an agreement.")),
                Paragraph(
                    Text("The two indices must be distinct. For "),
                    M(F.Id("a"), Sp, Eq, Sp, F.Id("b")),
                    Text(" all "),
                    M(D(2), Caret, Grp(F.Id("n"))),
                    Text(" values of "),
                    M(F.Id("k")),
                    Text(" give an agreement, while "),
                    M(Nu, Underscore, Grp(F.Id("n")), Open, F.Id("a"), Comma, Sp, F.Id("a"), Close, Sp, Eq, Sp, D(0)),
                    Text("."))),
            Theorem("nu_eq_ncard_associator", "Counting failures of associativity", NuEqNcardAssociatorFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The products on the right are formed in the standard algebra "),
                    M(F.Id("A"), Underscore, Grp(F.Id("m"))),
                    Text(" over "),
                    M(F.Id("F")),
                    Text(". The statement holds for all "),
                    M(F.Id("i"), Comma, Sp, F.Id("j")),
                    Text(", including equal indices and the index zero, where both sides vanish. In the "
                        + "octonions, "),
                    M(F.Id("m"), Sp, Eq, Sp, D(3)),
                    Text(", two distinct imaginary units "),
                    M(F.Id("e"), Underscore, Grp(F.Id("i")), Comma, Sp, F.Id("e"), Underscore, Grp(F.Id("j"))),
                    Text(" associate with the units of the quaternion algebra they generate and with no "
                        + "other unit. This gives "),
                    M(D(4)),
                    Text(" on both sides.")),
                Paragraph(
                    Text("Both triple products are the same basis vector up to sign. For independent "),
                    M(F.Id("i"), Comma, Sp, F.Id("j")),
                    Text(" the two signs differ exactly when the comparison in the preceding theorem fails "
                        + "for "),
                    M(F.Id("i")),
                    Text(" and "),
                    M(F.Id("j")),
                    Text(" at level "),
                    M(F.Id("m")),
                    Text(" and "),
                    M(F.Id("k")),
                    Text(" is not one of "),
                    M(D(0)),
                    Text(", "),
                    M(F.Id("i")),
                    Text(", "),
                    M(F.Id("j")),
                    Text(", "),
                    M(Op("xor"), Open, F.Id("i"), Comma, Sp, F.Id("j"), Close),
                    Text(". For dependent indices the algebra generated by "),
                    M(F.Id("e"), Underscore, Grp(F.Id("i")), Comma, Sp, F.Id("e"), Underscore, Grp(F.Id("j"))),
                    Text(" and "),
                    M(F.Id("e"), Underscore, Grp(F.Id("k"))),
                    Text(" is associative.")),
                Paragraph(
                    Text("In characteristic two all signs are "),
                    M(D(1)),
                    Text(" and the algebra is associative, so the count is always "),
                    M(D(0)),
                    Text(". The left side does not depend on the field and equals "),
                    M(Nu, Underscore, Grp(D(4)), Open, D(1), Comma, Sp, D(1, 0), Close, Sp, Eq, Sp, D(4)),
                    Text(" for "),
                    M(F.Id("m"), Sp, Eq, Sp, D(3)),
                    Text(", "),
                    M(F.Id("i"), Sp, Eq, Sp, D(1)),
                    Text(" and "),
                    M(F.Id("j"), Sp, Eq, Sp, D(2)),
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

    private static string Slug(string name) => "cd-plane-signs-" + name.Replace('_', '-').ToLowerInvariant();

    private static Formula AgreeFormula() => Seq(
            Forall, Sp, F.Id("n"), Comma, Sp, F.Id("a"), Comma, Sp, F.Id("b"), Comma, Sp, F.Id("k"), Sp, InMacro, Sp,
            Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp, Op("agree"), Underscore, Grp(F.Id("n")), Open, F.Id("a"),
            Comma, Sp, F.Id("b"), Comma, Sp, F.Id("k"), Close, Sp, Iff, Sp, SigmaLower, Underscore, Grp(F.Id("n")),
            Open, F.Id("a"), Comma, Sp, F.Id("k"), Close, Sp, SigmaLower, Underscore, Grp(F.Id("n")), Open, F.Id("a"),
            Comma, Sp, Op("xor"), Open, F.Id("k"), Comma, Sp, Op("xor"), Open, F.Id("a"), Comma, Sp, F.Id("b"), Close,
            Close, Close, Sp, Eq, Sp, SigmaLower, Underscore, Grp(F.Id("n")), Open, F.Id("b"), Comma, Sp, F.Id("k"),
            Close, Sp, SigmaLower, Underscore, Grp(F.Id("n")), Open, F.Id("b"), Comma, Sp, Op("xor"), Open, F.Id("k"),
            Comma, Sp, Op("xor"), Open, F.Id("a"), Comma, Sp, F.Id("b"), Close, Close, Close);

    private static Formula PartnerFormula() => Seq(
            Forall, Sp, F.Id("n"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp, Forall, Sp,
            F.Id("a"), Comma, Sp, F.Id("b"), Comma, Sp, F.Id("k"), Sp, Lt, Sp, D(2), Caret, Grp(F.Id("n")), Comma, Sp,
            Quad, Sp, Op("partner"), Open, F.Id("a"), Comma, Sp, F.Id("b"), Comma, Sp, F.Id("k"), Close, Sp, Eq, Sp,
            Op("xor"), Open, F.Id("k"), Comma, Sp, Op("xor"), Open, F.Id("a"), Comma, Sp, F.Id("b"), Close, Close);

    private static Formula PartnerInvolutionFormula() => Seq(
            Forall, Sp, F.Id("n"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp, Forall, Sp,
            F.Id("a"), Comma, Sp, F.Id("b"), Sp, Lt, Sp, D(2), Caret, Grp(F.Id("n")), Comma, Sp, Quad, Sp, F.Id("a"),
            Sp, Neq, Sp, F.Id("b"), Sp, Implies, Sp, Open, Forall, Sp, F.Id("k"), Sp, Lt, Sp, D(2), Caret,
            Grp(F.Id("n")), Comma, Sp, Quad, Sp, Op("partner"), Open, F.Id("a"), Comma, Sp, F.Id("b"), Comma, Sp,
            Op("partner"), Open, F.Id("a"), Comma, Sp, F.Id("b"), Comma, Sp, F.Id("k"), Close, Close, Sp, Eq, Sp,
            F.Id("k"), Close, Sp, Land, Sp, Open, Forall, Sp, F.Id("k"), Sp, Lt, Sp, D(2), Caret, Grp(F.Id("n")),
            Comma, Sp, Quad, Sp, Op("partner"), Open, F.Id("a"), Comma, Sp, F.Id("b"), Comma, Sp, F.Id("k"), Close,
            Sp, Neq, Sp, F.Id("k"), Close);

    private static Formula SignCasesFormula() => Seq(
            Forall, Sp, F.Id("n"), Comma, Sp, F.Id("a"), Comma, Sp, F.Id("b"), Sp, InMacro, Sp, Mathbb,
            Grp(F.Id("N")), Comma, Sp, Quad, Sp, SigmaLower, Underscore, Grp(F.Id("n")), Open, F.Id("a"), Comma, Sp,
            F.Id("b"), Close, Sp, Eq, Sp, D(1), Sp, Lor, Sp, SigmaLower, Underscore, Grp(F.Id("n")), Open, F.Id("a"),
            Comma, Sp, F.Id("b"), Close, Sp, Eq, Sp, Minus, D(1));

    private static Formula CardSignAgreementFormula() => Seq(
            Forall, Sp, F.Id("n"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp, Forall, Sp,
            F.Id("a"), Comma, Sp, F.Id("b"), Sp, Lt, Sp, D(2), Caret, Grp(F.Id("n")), Comma, Sp, Quad, Sp, F.Id("a"),
            Sp, Neq, Sp, F.Id("b"), Sp, Implies, Sp, Lvert, Sp, OpenBrace, Sp, F.Id("k"), Sp, Lt, Sp, D(2), Caret,
            Grp(F.Id("n")), Sp, Mid, Sp, Op("agree"), Underscore, Grp(F.Id("n")), Open, F.Id("a"), Comma, Sp,
            F.Id("b"), Comma, Sp, F.Id("k"), Close, Sp, CloseBrace, Sp, Rvert, Sp, Eq, Sp, D(2), Sp, Nu, Underscore,
            Grp(F.Id("n")), Open, F.Id("a"), Comma, Sp, F.Id("b"), Close);

    private static Formula NuEqNcardAssociatorFormula() => Seq(
            Forall, Sp, F.Id("F"), Sp, Op("field"), Comma, Sp, D(2), Sp, Neq, Sp, D(0), Sp, Op("in"), Sp, F.Id("F"),
            Comma, Sp, Quad, Sp, Forall, Sp, F.Id("m"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp,
            Forall, Sp, F.Id("i"), Comma, Sp, F.Id("j"), Sp, Lt, Sp, D(2), Caret, Grp(F.Id("m")), Comma, Sp, Quad, Sp,
            Nu, Underscore, Grp(F.Id("m"), Plus, D(1)), Open, F.Id("i"), Comma, Sp, D(2), Caret, Grp(F.Id("m")), Sp,
            Plus, Sp, F.Id("j"), Close, Sp, Eq, Sp, Lvert, Sp, OpenBrace, Sp, F.Id("k"), Sp, Lt, Sp, D(2), Caret,
            Grp(F.Id("m")), Sp, Mid, Sp, Open, F.Id("e"), Underscore, Grp(F.Id("i")), Sp, F.Id("e"), Underscore,
            Grp(F.Id("k")), Close, Sp, F.Id("e"), Underscore, Grp(F.Id("j")), Sp, Neq, Sp, F.Id("e"), Underscore,
            Grp(F.Id("i")), Sp, Open, F.Id("e"), Underscore, Grp(F.Id("k")), Sp, F.Id("e"), Underscore,
            Grp(F.Id("j")), Close, Sp, CloseBrace, Sp, Rvert);
}
