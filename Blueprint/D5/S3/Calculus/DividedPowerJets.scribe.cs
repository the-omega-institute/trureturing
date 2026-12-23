using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Calculus;

internal sealed class DividedPowerJetsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Calculus/DividedPowerJets.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Coefficient tuples over a commutative ring form truncated jets that read Hasse derivatives without division.",
        H("Divided-power jets over commutative rings"),
        Blocks(
            Paragraph(Text(
                "Let R be a commutative ring and n a natural number. A jet of order n is a tuple of coefficients in "
                    + "degrees 0 through n. Addition is coordinatewise and multiplication is the Cauchy product with "
                    + "all degrees above n discarded. The increment is the jet whose only nonzero entry is a one in "
                    + "degree one, and h denotes it below. A scalar x is identified with the jet having constant term x. "
                    + "The Hasse derivative of order k sends X^m to binomial(m,k) X^(m-k); it is written with a bracketed exponent.")),
            Item("jet-presentation", "jet_presentation", "The truncated polynomial ring in coordinates",
                Presentation(),
                "The isomorphism sends a tuple to the class of the polynomial with those coefficients. Its inverse reads "
                    + "the coefficients of any representative. The convolution law is respected because two polynomials "
                    + "have the same class exactly when their coefficients agree through degree n. The increment "
                    + "corresponds to X, so its power of order n+1 vanishes and its lower powers are coordinates."),
            Item("jet-evaluation", "aeval_jet", "Evaluation of a polynomial at an arbitrary jet",
                Evaluation(),
                "Write v as its constant term plus d. Translate P by the constant term and evaluate at d. Its coefficients "
                    + "are the Hasse derivatives there. The jet d has no constant term, so its power of order j starts in "
                    + "degree j and only orders up to k contribute in degree k. In degree two this gives "
                    + "P'(v_0) v_2 + P^[2](v_0) v_1^2."),
            Item("jet-taylor-readout", "aeval_add_increment", "The Taylor readout",
                Readout(),
                "Evaluation at x+h reads the value and every Hasse derivative through order n. "
                    + "No factorial is inverted: the coefficient of order two is the divided derivative itself, "
                    + "and twice it is the ordinary second derivative."),
            Item("hasse-chain-rule", "hasseDeriv_comp_eq_sum", "The chain rule for Hasse derivatives",
                ChainRule(),
                "Evaluate the composite at the jet X+h over the polynomial ring R[X]. Direct evaluation reads the Hasse "
                    + "derivative of the composite. Evaluating Q first gives a jet with constant term Q, and "
                    + "evaluation of P at that jet gives the sum. In order two the identity reads "
                    + "(P o Q)^[2] = (P^[2] o Q) (Q')^2 + (P' o Q) Q^[2]."),
            Item("derivative-determines-hasse", "iterate_derivative_determines_hasseDeriv_iff",
                "When ordinary derivatives suffice",
                Determination(),
                "The derivative of order k is k! times the Hasse derivative, which gives sufficiency. If k! r=0, "
                    + "the polynomials r X^k and 0 have equal derivatives of order k, while their Hasse derivatives are r and 0. "
                    + "Over a ring of characteristic two, X^2 therefore has zero second derivative and second Hasse derivative one."),
            Item("jet-inverse", "mul_inverse_formula", "The finite inverse series",
                Inverse(),
                "After scaling by u the jet is 1-d, where d has no constant term and its power of order n+1 vanishes. "
                    + "The finite geometric series is therefore an exact inverse. Only the constant term is inverted."),
            Item("jet-unit-criterion", "isUnit_iff_isUnit_coeff_zero", "Units are detected by the constant term",
                Disp(Seq(Call("IsUnit", V("a")), Sp, Leftrightarrow, Sp, Call("IsUnit", Low(V("a"), D(0))))),
                "Reading the constant term is a ring homomorphism, so units have unit constant terms. "
                    + "The finite inverse series supplies the converse."),
            Item("jet-unit-count", "card_units", "The number of units",
                Disp(Seq(Card(Units(Jets())), Eq, Card(Units(V("R"))), Sp, Card(V("R")), Caret, Grp(V("n")))),
                "A unit is given by a unit constant term and n unrestricted higher coefficients. The equality is an "
                    + "equality of natural-number cardinalities, which are zero for infinite types; no finiteness of R is assumed."))));

    private static DocumentBlock Item(string id, string name, string title, Formula statement, string text) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(statement), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))), DescribeRole.Theorem);

    private static Formula V(string name) => F.Id(name);
    private static Formula Low(Formula x, params Formula[] i) => Seq(x, Underscore, Grp(i));
    private static Formula High(Formula x, params Formula[] i) => Seq(x, Caret, Grp(i));
    private static Formula Paren(params Formula[] x) => Seq([Open, .. x, Close]);
    private static Formula Hasse(Formula p, Formula k) => High(p, OpenBracket, k, CloseBracket);
    private static Formula Call(string name, Formula x) => Seq(Operatorname, Grp(F.Id(name)), Paren(x));
    private static Formula Jets() => Seq(Low(V("J"), V("n")), Paren(V("R")));
    private static Formula Units(Formula x) => High(x, Times);
    private static Formula Card(Formula x) => Call("card", x);
    private static Formula SumTo(Formula lower, Formula upper) => Seq(Sum, Underscore, Grp(lower), Caret, Grp(upper), Sp);
    private static Formula From(string i, byte start) => Seq(V(i), Eq, D(start));

    private static Formula Presentation() => Disp(new Formula.Aligned([
        Seq(Exists, Sp, V("e"), InMacro, Sp, Low(Seq(Operatorname, Grp(F.Id("AlgIso"))), V("R")),
            Paren(Jets(), Comma, Sp, V("R"), OpenBracket, V("X"), CloseBracket, Slash,
                Paren(High(V("X"), V("n"), Plus, D(1)))), Comma),
        Seq(V("e"), Paren(V("a")), Eq,
            OpenBracket, SumTo(From("i", 0), V("n")), Low(V("a"), V("i")), High(V("X"), V("i")), CloseBracket, Comma, Sp,
            Low(Seq(High(V("e"), Minus, D(1)), Paren(OpenBracket, V("P"), CloseBracket)), V("i")), Eq,
            OpenBracket, High(V("X"), V("i")), CloseBracket, V("P"), Comma),
        Seq(High(V("h"), V("n"), Plus, D(1)), Eq, D(0), Comma, Sp,
            V("a"), Eq, SumTo(From("i", 0), V("n")), Low(V("a"), V("i")), High(V("h"), V("i"))),
    ]));

    private static Formula Evaluation() => Disp(Seq(
        Low(Seq(V("P"), Paren(V("v"))), V("k")), Eq, SumTo(From("j", 0), V("k")),
        Hasse(V("P"), V("j")), Paren(Low(V("v"), D(0))), Sp,
        Low(Paren(High(Paren(V("v"), Minus, Low(V("v"), D(0))), V("j"))), V("k"))));

    private static Formula Readout() => Disp(Seq(
        Low(Seq(V("P"), Paren(V("x"), Plus, V("h"))), V("k")), Eq, Hasse(V("P"), V("k")), Paren(V("x")),
        Comma, Sp, D(0), Le, Sp, V("k"), Le, Sp, V("n")));

    private static Formula ChainRule() => Disp(Seq(
        Hasse(Paren(V("P"), Circ, Sp, V("Q")), V("k")), Eq, SumTo(From("j", 0), V("k")),
        Paren(Hasse(V("P"), V("j")), Circ, Sp, V("Q")), Sp,
        OpenBracket, High(V("T"), V("k")), CloseBracket,
        High(Paren(SumTo(From("i", 1), V("k")), Hasse(V("Q"), V("i")), High(V("T"), V("i"))), V("j"))));

    private static Formula Determination() => Disp(new Formula.Aligned([
        Seq(Paren(Forall, Sp, V("P"), Comma, V("Q"), InMacro, Sp, V("R"), OpenBracket, V("X"), CloseBracket, Comma, Sp,
            High(V("P"), Paren(V("k"))), Eq, High(V("Q"), Paren(V("k"))), Sp, Rightarrow, Sp,
            Hasse(V("P"), V("k")), Eq, Hasse(V("Q"), V("k")))),
        Seq(Leftrightarrow, Sp, Paren(Forall, Sp, V("r"), InMacro, Sp, V("R"), Comma, Sp,
            V("k"), Bang, V("r"), Eq, D(0), Sp, Rightarrow, Sp, V("r"), Eq, D(0))),
    ]));

    private static Formula Inverse() => Disp(Seq(
        V("u"), Low(V("a"), D(0)), Eq, D(1), Sp, Rightarrow, Sp,
        V("a"), Sp, V("u"), SumTo(From("j", 0), V("n")),
        High(Paren(Minus, V("u"), Paren(V("a"), Minus, Low(V("a"), D(0)))), V("j")), Eq, D(1)));
}
