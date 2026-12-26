using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.CayleyDicksonNullity;

internal sealed class ZeroDivisorsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Algebra/CayleyDicksonNullity/ZeroDivisors.";
    private static readonly LibraryNoteRef Zhilina =
        LibraryNoteRef.Create("D5/L/Algebra/zhilina2021orthogonalitygraphs");
    private static readonly LibraryNoteRef Wilmot =
        LibraryNoteRef.Create("D5/L/Algebra/wilmot2025cayleydickson");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which sums and differences of two basis vectors are zero divisors in the standard Cayley–Dickson "
        + "algebras, and how many annihilating pairs there are.",
        H("Two-term zero divisors"),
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
                Text("A left zero divisor is an element "),
                M(F.Id("x")),
                Text(" with "),
                M(F.Id("x"), Sp, F.Id("y"), Sp, Eq, Sp, D(0)),
                Text(" for some "),
                M(F.Id("y"), Sp, Neq, Sp, D(0)),
                Text(". Sums and differences of two basis vectors are the simplest candidates. All algebras "
                    + "in this document are standard, and the characteristic of the field is not two.")),
            Theorem("zero_divisor_iff", "The zero divisor criterion", ZeroDivisorIffFormula(), AssessedProvenance.FromLiterature(Zhilina),
                Paragraph(
                    Text("The hypothesis says that "),
                    M(F.Id("t")),
                    Text(" is the highest position in which the indices "),
                    M(F.Id("a")),
                    Text(" and "),
                    M(F.Id("b")),
                    Text(" differ. Such a position exists for any two distinct indices. If they lie in "
                        + "opposite halves, "),
                    M(F.Id("a"), Sp, Eq, Sp, F.Id("i")),
                    Text(" and "),
                    M(F.Id("b"), Sp, Eq, Sp, D(2), Caret, Grp(F.Id("m")), Sp, Plus, Sp, F.Id("j")),
                    Text(" with "),
                    M(F.Id("i"), Comma, Sp, F.Id("j"), Sp, Lt, Sp, D(2), Caret, Grp(F.Id("m"))),
                    Text(", then "),
                    M(F.Id("t"), Sp, Eq, Sp, F.Id("m")),
                    Text(", and the element is a zero divisor exactly when "),
                    M(F.Id("m"), Sp, Geq, Sp, D(3)),
                    Text(" and "),
                    M(F.Id("i"), Comma, Sp, F.Id("j")),
                    Text(" are distinct and nonzero.")),
                Paragraph(
                    Text("The nullity of left and right multiplication is "),
                    M(Nu, Underscore, Grp(F.Id("n")), Open, F.Id("a"), Comma, Sp, F.Id("b"), Close),
                    Text(" by "),
                    Ref("D5/S3/Algebra/CayleyDicksonNullity/TwoTermRank.finrank_ker_standard"),
                    Text(", and "),
                    Ref("D5/S3/Algebra/CayleyDicksonNullity/PairNullity.nu_ne_zero_iff"),
                    Text(" decides when this integer is positive.")),
                Paragraph(
                    Text("For real algebras and indices in opposite halves, the first of them nonzero, this "
                        + "is a case of Corollary 3.21 in Zhilina's paper, which also allows the parameter "
                        + "value "),
                    M(D(1)),
                    Text(". The elements "),
                    M(
                        F.Id("e"), Underscore, Grp(D(0)), Sp, Plus, Sp, F.Id("s"), Sp, F.Id("e"), Underscore,
                        Grp(D(2), Caret, Grp(F.Id("m")), Sp, Plus, Sp, F.Id("j"))),
                    Text(" have a nonzero real part and are not covered there. Pairs in one half reduce to "
                        + "the smaller algebra in which they first separate.")),
                Paragraph(
                    Text("The characteristic must not be two. Otherwise "),
                    M(
                        Open, F.Id("e"), Underscore, Grp(D(0)), Sp, Plus, Sp, F.Id("e"), Underscore, Grp(D(1)), Close,
                        Caret, Grp(D(2)), Sp, Eq, Sp, D(1), Sp, Plus, Sp, D(2), Sp, F.Id("e"), Underscore, Grp(D(1)),
                        Sp, Minus, Sp, D(1), Sp, Eq, Sp, D(0)),
                    Text(" already in the algebra with two basis vectors, where the criterion with "),
                    M(F.Id("t"), Sp, Eq, Sp, D(0)),
                    Text(" excludes zero divisors."))),
            Theorem("opposite_half_distribution", "Indices in opposite halves", OppositeHalfDistributionFormula(), AssessedProvenance.FromRepo(Zhilina),
                Paragraph(
                    Text("All products are formed in the standard algebra with "),
                    M(D(2), Caret, Grp(F.Id("m"), Plus, D(1))),
                    Text(" basis vectors. For "),
                    M(F.Id("m"), Sp, Eq, Sp, D(3)),
                    Text(" there are "),
                    M(D(4, 2)),
                    Text(" zero divisors and "),
                    M(D(2, 2)),
                    Text(" other elements among the "),
                    M(D(6, 4)),
                    Text(" pairs of indices, and the only nonzero nullity is "),
                    M(D(4)),
                    Text(". The rational case "),
                    M(F.Id("m"), Sp, Eq, Sp, D(3)),
                    Text(" is part of "),
                    Ref("D5/S3/Algebra/CayleyDicksonLeftRank.sedenion_statistics"),
                    Text(".")),
                Paragraph(
                    Text("The two counts follow from the criterion, since the independent pairs are the "
                        + "ordered pairs of distinct nonzero indices. For an independent pair the nullity is "),
                    M(
                        D(2), Caret, Grp(F.Id("m")), Sp, Minus, Sp, D(4), Sp, Minus, Sp, D(2), Sp, Nu, Underscore,
                        Grp(F.Id("m")), Open, F.Id("i"), Comma, Sp, F.Id("j"), Close),
                    Text(". The values "),
                    M(Nu, Underscore, Grp(F.Id("m")), Open, F.Id("i"), Comma, Sp, F.Id("j"), Close),
                    Text(" on independent pairs are all multiples of four below "),
                    M(D(2), Caret, Grp(F.Id("m"), Minus, D(1))),
                    Text(", by "),
                    Ref("D5/S3/Algebra/CayleyDicksonNullity/PairNullity.nu_distribution"),
                    Text(" and the example "),
                    M(Nu, Underscore, Grp(F.Id("m")), Open, D(1), Comma, Sp, D(2), Close, Sp, Eq, Sp, D(0)),
                    Text(".")),
                Paragraph(
                    Text("Both hypotheses are needed. For "),
                    M(F.Id("m"), Sp, Eq, Sp, D(2)),
                    Text(" the algebra consists of the octonions over "),
                    M(F.Id("F")),
                    Text(", where none of the "),
                    M(D(1, 6)),
                    Text(" elements is a zero divisor, while the first formula gives "),
                    M(D(6)),
                    Text(". In characteristic two the element "),
                    M(
                        F.Id("e"), Underscore, Grp(D(0)), Sp, Plus, Sp, F.Id("e"), Underscore, Grp(D(2), Caret,
                        Grp(F.Id("m")))),
                    Text(" has the square "),
                    M(D(0)),
                    Text(", although the pair "),
                    M(Open, D(0), Comma, Sp, D(0), Close),
                    Text(" is not independent."))),
            Theorem("two_mul_ncard_zero_divisor_pairs", "The number of annihilating pairs", TwoMulNcardZeroDivisorPairsFormula(), AssessedProvenance.FromLiterature(Wilmot),
                Paragraph(
                    Text("The products are formed in the standard algebra with "),
                    M(D(2), Caret, Grp(F.Id("n"), Plus, D(1))),
                    Text(" basis vectors. The set consists of unordered pairs of two-element sets of "
                        + "indices. For "),
                    M(F.Id("n"), Sp, Eq, Sp, D(0)),
                    Text(" and "),
                    M(F.Id("n"), Sp, Eq, Sp, D(1)),
                    Text(" the factor "),
                    M(D(2), Caret, Grp(F.Id("n")), Sp, Minus, Sp, D(4)),
                    Text(" is read as zero. For "),
                    M(F.Id("n"), Sp, Eq, Sp, D(3)),
                    Text(" the count is "),
                    M(D(8, 4)),
                    Text(", the number of such pairs in the sedenions.")),
                Paragraph(
                    Text("A product "),
                    M(
                        Open, F.Id("e"), Underscore, Grp(F.Id("a")), Sp, Plus, Sp, F.Id("s"), Sp, F.Id("e"),
                        Underscore, Grp(F.Id("b")), Close, Open, F.Id("e"), Underscore, Grp(F.Id("c")), Sp, Plus, Sp,
                        F.Id("t"), Sp, F.Id("e"), Underscore, Grp(F.Id("d")), Close),
                    Text(" with "),
                    M(F.Id("a"), Sp, Neq, Sp, F.Id("b")),
                    Text(" and "),
                    M(F.Id("c"), Sp, Neq, Sp, F.Id("d")),
                    Text(" can vanish for some signs only if "),
                    M(
                        F.Id("d"), Sp, Eq, Sp, Op("xor"), Open, F.Id("c"), Comma, Sp, Op("xor"), Open, F.Id("a"),
                        Comma, Sp, F.Id("b"), Close, Close),
                    Text(" and the signs of "),
                    M(F.Id("e"), Underscore, Grp(F.Id("a"))),
                    Text(" and "),
                    M(F.Id("e"), Underscore, Grp(F.Id("b"))),
                    Text(" agree on the plane of "),
                    M(F.Id("e"), Underscore, Grp(F.Id("c")), Comma, Sp, F.Id("e"), Underscore, Grp(F.Id("d"))),
                    Text(". By "),
                    Ref("D5/S3/Algebra/CayleyDicksonNullity/PlaneSigns.card_sign_agreement"),
                    Text(" every set "),
                    M(OpenBrace, Sp, F.Id("a"), Comma, Sp, F.Id("b"), Sp, CloseBrace),
                    Text(" has exactly "),
                    M(Nu, Underscore, Grp(F.Id("n"), Plus, D(1)), Open, F.Id("a"), Comma, Sp, F.Id("b"), Close),
                    Text(" partners "),
                    M(OpenBrace, Sp, F.Id("c"), Comma, Sp, F.Id("d"), Sp, CloseBrace),
                    Text(". Conjugation reverses products, so the relation is symmetric. No set is its own "
                        + "partner. The number of edges of a finite graph is half the sum of its degrees, and "),
                    Ref("D5/S3/Algebra/CayleyDicksonNullity/PairNullity.sum_nu"),
                    Text(" evaluates this sum.")),
                Paragraph(
                    Text("The real case is Theorem 11 of Wilmot, stated there with "),
                    M(F.Id("N"), Sp, Eq, Sp, D(2), Caret, Grp(F.Id("n")), Sp, Minus, Sp, D(1)),
                    Text(" as "),
                    M(
                        F.Id("N"), Sp, Open, F.Id("N"), Sp, Minus, Sp, D(1), Close, Open, F.Id("N"), Sp, Minus, Sp,
                        D(3), Close, Sp, Slash, Sp, D(2)),
                    Text(".")),
                Paragraph(
                    Text("In characteristic two the formula fails for "),
                    M(F.Id("n"), Sp, Eq, Sp, D(0)),
                    Text(". It gives "),
                    M(D(0)),
                    Text(", but "),
                    M(
                        Open, F.Id("e"), Underscore, Grp(D(0)), Sp, Plus, Sp, F.Id("e"), Underscore, Grp(D(1)), Close,
                        Caret, Grp(D(2)), Sp, Eq, Sp, D(0)),
                    Text("."))))));

    private static DocumentBlock Theorem(
        string name, string title, Formula formula, AssessedProvenance provenance, params DocumentBlock[] text) =>
        Describe.Lean(DescribeId.Create(Slug(name)), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(Disp(formula)), provenance, Blocks(text), DescribeRole.Theorem);

    private static Inline M(params Formula[] items) => Math(In(Seq(items)));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static string Slug(string name) => "cd-zero-divisors-" + name.Replace('_', '-').ToLowerInvariant();

    private static Formula ZeroDivisorIffFormula() => Seq(
            Forall, Sp, F.Id("F"), Sp, Op("field"), Comma, Sp, D(2), Sp, Neq, Sp, D(0), Sp, Op("in"), Sp, F.Id("F"),
            Comma, Sp, Quad, Sp, Forall, Sp, F.Id("n"), Comma, Sp, F.Id("t"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")),
            Comma, Sp, Quad, Sp, Forall, Sp, F.Id("a"), Comma, Sp, F.Id("b"), Sp, Lt, Sp, D(2), Caret, Grp(F.Id("n")),
            Comma, Sp, Quad, Sp, Forall, Sp, F.Id("s"), Sp, InMacro, Sp, OpenBrace, Sp, D(1), Comma, Sp, Minus, D(1),
            Sp, CloseBrace, Comma, Sp, Quad, Sp, Op("bit"), Underscore, Grp(F.Id("t")), Open, F.Id("a"), Close, Sp,
            Neq, Sp, Op("bit"), Underscore, Grp(F.Id("t")), Open, F.Id("b"), Close, Sp, Land, Sp, Open, Forall, Sp,
            F.Id("u"), Sp, Gt, Sp, F.Id("t"), Comma, Sp, Quad, Sp, Op("bit"), Underscore, Grp(F.Id("u")), Open,
            F.Id("a"), Close, Sp, Eq, Sp, Op("bit"), Underscore, Grp(F.Id("u")), Open, F.Id("b"), Close, Close, Sp,
            Implies, Sp, Open, Open, Exists, Sp, F.Id("y"), Sp, Neq, Sp, D(0), Comma, Sp, Quad, Sp, Open, F.Id("e"),
            Underscore, Grp(F.Id("a")), Sp, Plus, Sp, F.Id("s"), Sp, F.Id("e"), Underscore, Grp(F.Id("b")), Close, Sp,
            F.Id("y"), Sp, Eq, Sp, D(0), Close, Sp, Iff, Sp, D(3), Sp, Leq, Sp, F.Id("t"), Sp, Land, Sp, Op("I"),
            Open, F.Id("a"), Sp, Op("mod"), Sp, D(2), Caret, Grp(F.Id("t")), Comma, Sp, F.Id("b"), Sp, Op("mod"), Sp,
            D(2), Caret, Grp(F.Id("t")), Close, Close, Sp, Land, Sp, Open, Open, Exists, Sp, F.Id("y"), Sp, Neq, Sp,
            D(0), Comma, Sp, Quad, Sp, F.Id("y"), Sp, Open, F.Id("e"), Underscore, Grp(F.Id("a")), Sp, Plus, Sp,
            F.Id("s"), Sp, F.Id("e"), Underscore, Grp(F.Id("b")), Close, Sp, Eq, Sp, D(0), Close, Sp, Iff, Sp, D(3),
            Sp, Leq, Sp, F.Id("t"), Sp, Land, Sp, Op("I"), Open, F.Id("a"), Sp, Op("mod"), Sp, D(2), Caret,
            Grp(F.Id("t")), Comma, Sp, F.Id("b"), Sp, Op("mod"), Sp, D(2), Caret, Grp(F.Id("t")), Close, Close);

    private static Formula OppositeHalfDistributionFormula() => Seq(
            Forall, Sp, F.Id("F"), Sp, Op("field"), Comma, Sp, D(2), Sp, Neq, Sp, D(0), Sp, Op("in"), Sp, F.Id("F"),
            Comma, Sp, Quad, Sp, Forall, Sp, F.Id("m"), Sp, Geq, Sp, D(3), Comma, Sp, Quad, Sp, Forall, Sp, F.Id("s"),
            Sp, InMacro, Sp, OpenBrace, Sp, D(1), Comma, Sp, Minus, D(1), Sp, CloseBrace, Comma, Sp, Quad, Sp, Lvert,
            Sp, OpenBrace, Sp, Open, F.Id("i"), Comma, Sp, F.Id("j"), Close, Sp, Mid, Sp, F.Id("i"), Comma, Sp,
            F.Id("j"), Sp, Lt, Sp, D(2), Caret, Grp(F.Id("m")), Comma, Sp, Exists, Sp, F.Id("y"), Sp, Neq, Sp, D(0),
            Comma, Sp, Open, F.Id("e"), Underscore, Grp(F.Id("i")), Sp, Plus, Sp, F.Id("s"), Sp, F.Id("e"),
            Underscore, Grp(D(2), Caret, Grp(F.Id("m")), Sp, Plus, Sp, F.Id("j")), Close, Sp, F.Id("y"), Sp, Eq, Sp,
            D(0), Sp, CloseBrace, Sp, Rvert, Sp, Eq, Sp, Open, D(2), Caret, Grp(F.Id("m")), Sp, Minus, Sp, D(1),
            Close, Open, D(2), Caret, Grp(F.Id("m")), Sp, Minus, Sp, D(2), Close, Sp, Land, Sp, Lvert, Sp, OpenBrace,
            Sp, Open, F.Id("i"), Comma, Sp, F.Id("j"), Close, Sp, Mid, Sp, F.Id("i"), Comma, Sp, F.Id("j"), Sp, Lt,
            Sp, D(2), Caret, Grp(F.Id("m")), Comma, Sp, Neg, Sp, Exists, Sp, F.Id("y"), Sp, Neq, Sp, D(0), Comma, Sp,
            Open, F.Id("e"), Underscore, Grp(F.Id("i")), Sp, Plus, Sp, F.Id("s"), Sp, F.Id("e"), Underscore, Grp(D(2),
            Caret, Grp(F.Id("m")), Sp, Plus, Sp, F.Id("j")), Close, Sp, F.Id("y"), Sp, Eq, Sp, D(0), Sp, CloseBrace,
            Sp, Rvert, Sp, Eq, Sp, D(3), Sp, Cdot, Sp, D(2), Caret, Grp(F.Id("m")), Sp, Minus, Sp, D(2), Sp, Land, Sp,
            OpenBrace, Sp, F.Id("d"), Sp, Neq, Sp, D(0), Sp, Mid, Sp, Exists, Sp, F.Id("i"), Comma, Sp, F.Id("j"), Sp,
            Lt, Sp, D(2), Caret, Grp(F.Id("m")), Comma, Sp, F.Id("d"), Sp, Eq, Sp, Op("dim"), Sp, OpenBrace, Sp,
            F.Id("y"), Sp, Mid, Sp, Open, F.Id("e"), Underscore, Grp(F.Id("i")), Sp, Plus, Sp, F.Id("s"), Sp,
            F.Id("e"), Underscore, Grp(D(2), Caret, Grp(F.Id("m")), Sp, Plus, Sp, F.Id("j")), Close, Sp, F.Id("y"),
            Sp, Eq, Sp, D(0), Sp, CloseBrace, Sp, CloseBrace, Sp, Eq, Sp, OpenBrace, Sp, D(8), Sp, F.Id("x"), Sp,
            Plus, Sp, D(4), Sp, Mid, Sp, F.Id("x"), Sp, Lt, Sp, D(2), Caret, Grp(F.Id("m"), Minus, D(3)), Sp,
            CloseBrace);

    private static Formula TwoMulNcardZeroDivisorPairsFormula() => Seq(
            Forall, Sp, F.Id("F"), Sp, Op("field"), Comma, Sp, D(2), Sp, Neq, Sp, D(0), Sp, Op("in"), Sp, F.Id("F"),
            Comma, Sp, Quad, Sp, Forall, Sp, F.Id("n"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp,
            D(2), Sp, Lvert, Sp, OpenBrace, Sp, OpenBrace, Sp, OpenBrace, Sp, F.Id("a"), Comma, Sp, F.Id("b"), Sp,
            CloseBrace, Comma, Sp, OpenBrace, Sp, F.Id("c"), Comma, Sp, F.Id("d"), Sp, CloseBrace, Sp, CloseBrace, Sp,
            Mid, Sp, F.Id("a"), Comma, Sp, F.Id("b"), Comma, Sp, F.Id("c"), Comma, Sp, F.Id("d"), Sp, Lt, Sp, D(2),
            Caret, Grp(F.Id("n"), Plus, D(1)), Comma, Sp, F.Id("a"), Sp, Neq, Sp, F.Id("b"), Comma, Sp, F.Id("c"), Sp,
            Neq, Sp, F.Id("d"), Comma, Sp, Exists, Sp, F.Id("s"), Comma, Sp, F.Id("t"), Sp, InMacro, Sp, OpenBrace,
            Sp, D(1), Comma, Sp, Minus, D(1), Sp, CloseBrace, Comma, Sp, Open, F.Id("e"), Underscore, Grp(F.Id("a")),
            Sp, Plus, Sp, F.Id("s"), Sp, F.Id("e"), Underscore, Grp(F.Id("b")), Close, Open, F.Id("e"), Underscore,
            Grp(F.Id("c")), Sp, Plus, Sp, F.Id("t"), Sp, F.Id("e"), Underscore, Grp(F.Id("d")), Close, Sp, Eq, Sp,
            D(0), Sp, CloseBrace, Sp, Rvert, Sp, Eq, Sp, Open, D(2), Caret, Grp(F.Id("n")), Sp, Minus, Sp, D(1),
            Close, Open, D(2), Caret, Grp(F.Id("n")), Sp, Minus, Sp, D(2), Close, Open, D(2), Caret, Grp(F.Id("n")),
            Sp, Minus, Sp, D(4), Close);
}
