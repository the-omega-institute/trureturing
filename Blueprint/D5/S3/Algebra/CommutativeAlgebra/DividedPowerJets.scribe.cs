using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.CommutativeAlgebra;

internal sealed class DividedPowerJetsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Algebra/CommutativeAlgebra/DividedPowerJets.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Truncated jets read Hasse derivatives without division and give their chain rule in every order.",
        H("Divided-power jets"),
        Blocks(
            Paragraph(
                Text("Let R be a commutative semiring and n a natural number. The jets of order n are the tuples "),
                Math(Seq(V("a"), Eq, Family("a", 0))),
                Text(" of elements of R. They form a set "), Math(Jets()),
                Text(", and a subscript on a jet always reads the coefficient in that degree. Addition is coordinatewise. "
                    + "Multiplication is the Cauchy product with all degrees above n discarded: "),
                Math(Seq(Low(Paren(V("a"), V("b")), V("k")), Eq, SumTo(From("i", 0), V("k")),
                    Low(V("a"), V("i")), Low(V("b"), V("k"), Minus, V("i")))),
                Text(" for k at most n. The increment h has a one in degree one and zeros elsewhere; for n=0 there is no "
                    + "degree one and h is zero. An element r of R is identified with the jet having constant term r "
                    + "and no other terms.")),
            Paragraph(
                Text("Throughout, P and Q are polynomials over R, r and x are elements of R, and d is a jet of order n. Here "), Math(CoeffOf(V("i"), V("P"))),
                Text(" is the coefficient of P in degree i, and "), Math(Hasse(V("P"), V("k"))),
                Text(" is its Hasse derivative of order k. The Hasse derivative is additive and sends "),
                Math(Seq(V("c"), High(V("X"), V("m")))), Text(" to "),
                Math(Seq(Call("binom", Seq(V("m"), Comma, V("k"))), V("c"), High(V("X"), V("m"), Minus, V("k")))),
                Text(", or to zero when m is less than k.")),
            Item("jet-increment-readout", "aeval_increment", "Coefficients as values at the increment",
                Disp(Seq(Low(Seq(V("P"), Paren(V("h"))), V("i")), Eq, CoeffOf(V("i"), V("P")), Comma, Sp, UpTo("i", 0))),
                "Truncating the coefficients of a polynomial is a homomorphism onto the jets. "
                    + "It sends X to h, so it is evaluation at h."),
            Item("jet-evaluation", "aeval_jet", "Evaluation at an arbitrary jet",
                Evaluation(),
                "Translate P by r and evaluate at d. The coefficients of the translate are the Hasse derivatives at r. "
                    + "The jet d has no constant term, so its power of order j starts in degree j and only orders up to k "
                    + "can contribute in degree k. Every jet has the form r+d with d of this kind. "
                    + "The hypothesis on d cannot be dropped: for P=X and k=0 the left side is r plus the constant term of d, "
                    + "while the right side is r. This remark is not formalized."),
            Item("jet-taylor-readout", "aeval_add_increment", "The Taylor readout",
                Disp(Seq(Low(Seq(V("P"), Paren(V("x"), Plus, V("h"))), V("k")), Eq, Hasse(V("P"), V("k")), Paren(V("x")),
                    Comma, Sp, UpTo("k", 0))),
                "Evaluation at x+h reads the value and every Hasse derivative of order at most n, without inverting a "
                    + "factorial. Twice the second Hasse derivative is the ordinary second derivative. In characteristic two "
                    + "the square of X has zero second derivative, while its second Hasse derivative is one."),
            Item("hasse-chain-rule", "hasseDeriv_comp_eq_sum", "The chain rule for Hasse derivatives",
                ChainRule(),
                "Here P and Q are polynomials over a commutative semiring, k is any order, and T is a polynomial "
                    + "variable over R[X]. Evaluate the composite at the jet X+h of order k over the semiring R[X]. Direct "
                    + "evaluation reads the Hasse derivative of the composite. Evaluating Q first gives a jet with constant "
                    + "term Q whose higher part is the displayed sum at T=h, and evaluating P at that jet gives the right side. "
                    + "Commutativity of R is used. Reading the same formula over a noncommutative ring, with P the square of X, "
                    + "Q=aX+bXX and k=1, the coefficient of XX is 3(ab+ba) on the left and 4ab+2ba on the right, "
                    + "so equality forces ab=ba. This hand computation is not formalized."))));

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
    private static Formula SumTo(Formula lower, Formula upper) => Seq(Sum, Underscore, Grp(lower), Caret, Grp(upper), Sp);
    private static Formula From(string i, byte start) => Seq(V(i), Eq, D(start));
    private static Formula UpTo(string i, byte start) => Seq(D(start), Le, Sp, V(i), Le, Sp, V("n"));
    private static Formula Family(string a, byte start) => Low(Paren(Low(V(a), V("i"))), UpTo("i", start));
    private static Formula CoeffOf(Formula i, Formula p) => Seq(Low(Seq(Operatorname, Grp(F.Id("coeff"))), i), Paren(p));

    private static Formula Evaluation() => Disp(Seq(
        Low(V("d"), D(0)), Eq, D(0), Sp, Rightarrow, Sp,
        Low(Seq(V("P"), Paren(V("r"), Plus, V("d"))), V("k")), Eq, SumTo(From("j", 0), V("k")),
        Hasse(V("P"), V("j")), Paren(V("r")), Sp, Low(Paren(High(V("d"), V("j"))), V("k")),
        Comma, Sp, UpTo("k", 0)));

    private static Formula ChainRule() => Disp(Seq(
        Hasse(Paren(V("P"), Circ, Sp, V("Q")), V("k")), Eq, SumTo(From("j", 0), V("k")),
        Paren(Hasse(V("P"), V("j")), Circ, Sp, V("Q")), Sp,
        CoeffOf(V("k"),
            High(Paren(SumTo(From("i", 1), V("k")), Hasse(V("Q"), V("i")), High(V("T"), V("i"))), V("j")))));
}
