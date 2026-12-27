using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Dynamics.Symbolic.BlockInflation;

internal sealed class LinearRulesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Dynamics/Symbolic/BlockInflation/LinearRules.";

    private static readonly LibraryNoteRef AutomaticRules =
        LibraryNoteRef.Create("D5/L/RegularSequences/allouchehaeselerpeitgenskordev1996linear");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Multiplication by a Laurent polynomial p satisfies the scale law at b exactly when the b-th power of "
            + "p(x) is p(x^b); over a domain this leaves monomials, unless b is a power of the characteristic.",
        H("Linear Rules and the Equation p(x)^b = p(x^b)"),
        Blocks(
            Paragraph(Text("Let the symbols be elements of a commutative ring R. A linear rule of finite range replaces "
                + "the symbol at v by a fixed combination of the symbols at the cells v - u. Its coefficients are "
                + "recorded by a Laurent polynomial p in several variables, and b steps of the rule are recorded "
                + "by the b-th power of p. The sum of a cell and its left neighbour is p = 1 + x.")),
            Paragraph(Text("The question whether such a rule looks the same after an enlargement by b becomes a question "
                + "about one polynomial: is the b-th power of p(x) equal to p(x^b)? For 1 + x modulo 2 and b = 2 "
                + "the answer is yes, because the square of 1 + x is 1 + x^2 modulo 2. This is the reason why the "
                + "triangle of Pascal modulo 2 is self-similar. Over the rational numbers the square of 1 + x has "
                + "the additional term 2 x, and the answer is no.")),
            Definition("linear-rule", "linearRule", "The linear rule of a Laurent polynomial",
                StatementSource.FromAuthor(Rows(
                    Seq(Forall, Sp, F.Id("G"), Colon, Sp, Op("AddGroup"), Comma, Sp, SemiSpace, F.Id("R"), Colon, Sp,
                        Op("CommRing"), Comma, Sp, SemiSpace, F.Id("p"), Sp, InMacro, Sp, F.Id("R"), OpenBracket,
                        F.Id("G"), CloseBracket, Comma, Sp, SemiSpace, F.Id("f"), Colon, Sp, F.Id("G"), Sp, To, Sp,
                        F.Id("R"), Comma, Sp, SemiSpace, F.Id("v"), Sp, InMacro, Sp, F.Id("G"), Comma),
                    Seq(Quad, Sp, F.Id("F"), Underscore, F.Id("p"), Open, F.Id("f"), Close, Open, F.Id("v"), Close,
                        Eq, Sp, Sum, Sp, Underscore, Grp(F.Id("u"), Sp, InMacro, Sp, F.Id("G")), F.Id("p"),
                        Underscore, F.Id("u"), Sp, Cdot, Sp, F.Id("f"), Open, F.Id("v"), Minus, F.Id("u"), Close))),
                "An element p of R[G] is a finite sum of terms p_u x^u with exponents u in G. For a power of the "
                + "integers as G these are the Laurent polynomials in several variables. Only finitely many terms of "
                + "the sum are different from zero, and f may be any function on the lattice. In the theorems below "
                + "the lattice is the set of all integer vectors with coordinates indexed by any set, finite or "
                + "infinite."),
            Definition("dilated-polynomial", "dilate", "The substitution of x^b for x",
                StatementSource.FromAuthor(Rows(
                    Seq(Forall, Sp, F.Id("G"), Colon, Sp, Op("AddCommMonoid"), Comma, Sp, SemiSpace, F.Id("R"), Colon,
                        Sp, Op("CommRing"), Comma, Sp, SemiSpace, F.Id("b"), Sp, InMacro, Sp, N, Comma, Sp, SemiSpace,
                        F.Id("p"), Sp, InMacro, Sp, F.Id("R"), OpenBracket, F.Id("G"), CloseBracket, Comma, Sp, Quad,
                        Sp, F.Id("p"), Open, F.Id("x"), Caret, F.Id("b"), Close, Eq, Sp, Sum, Sp, Underscore,
                        Grp(F.Id("u"), Sp, InMacro, Sp, F.Id("G")), F.Id("p"), Underscore, F.Id("u"), Sp, F.Id("x"),
                        Caret, Grp(F.Id("b"), Sp, Cdot, Sp, F.Id("u"))))),
                "All exponents are multiplied by b and the coefficients are kept. For b at least 1 on the lattice "
                + "this is an injective homomorphism of rings."),
            Theorem("dilated-term", "dilate_single", "The substitution on a single term",
                Rows(
                    Seq(Forall, Sp, F.Id("G"), Colon, Sp, Op("AddCommMonoid"), Comma, Sp, SemiSpace, F.Id("R"), Colon,
                        Sp, Op("CommRing"), Comma, Sp, SemiSpace, F.Id("b"), Sp, InMacro, Sp, N, Comma, Sp, SemiSpace,
                        F.Id("u"), Sp, InMacro, Sp, F.Id("G"), Comma, Sp, SemiSpace, F.Id("c"), Sp, InMacro, Sp,
                        F.Id("R"), Comma, Sp, SemiSpace, F.Id("p"), Sp, InMacro, Sp, F.Id("R"), OpenBracket,
                        F.Id("G"), CloseBracket, Comma),
                    Seq(Quad, Sp, F.Id("p"), Eq, F.Id("c"), Sp, F.Id("x"), Caret, F.Id("u"), Sp, Rightarrow, Sp,
                        F.Id("p"), Open, F.Id("x"), Caret, F.Id("b"), Close, Eq, F.Id("c"), Sp, F.Id("x"), Caret,
                        Grp(F.Id("b"), Sp, Cdot, Sp, F.Id("u")))),
                AssessedProvenance.FromRepo(),
                "This is the definition read on one term. It is stated because the proofs below, and those modulo a "
                + "prime power, treat polynomials term by term."),
            Theorem("dilated-coefficients", "coeff_dilate_nsmul", "The coefficients after the substitution",
                Rows(
                    Seq(Forall, Sp, F.Id("G"), Colon, Sp, Op("AddCommMonoid"), Comma, Sp, SemiSpace, F.Id("R"), Colon,
                        Sp, Op("CommRing"), Comma, Sp, SemiSpace, F.Id("b"), Sp, InMacro, Sp, N, Comma, Sp, SemiSpace,
                        Open, Forall, Sp, F.Id("v"), Comma, Sp, F.Id("w"), Sp, InMacro, Sp, F.Id("G"), Comma, Sp,
                        SemiSpace, F.Id("b"), Sp, Cdot, Sp, F.Id("v"), Eq, F.Id("b"), Sp, Cdot, Sp, F.Id("w"), Sp,
                        Rightarrow, Sp, F.Id("v"), Eq, F.Id("w"), Close, Sp, Rightarrow),
                    Seq(Quad, Sp, Forall, Sp, F.Id("p"), Sp, InMacro, Sp, F.Id("R"), OpenBracket, F.Id("G"),
                        CloseBracket, Comma, Sp, SemiSpace, F.Id("u"), Sp, InMacro, Sp, F.Id("G"), Comma, Sp,
                        SemiSpace, Open, F.Id("p"), Open, F.Id("x"), Caret, F.Id("b"), Close, Close, Underscore,
                        Grp(F.Id("b"), Sp, Cdot, Sp, F.Id("u")), Eq, F.Id("p"), Underscore, F.Id("u"))),
                AssessedProvenance.FromRepo(),
                "The coefficient of p(x^b) at the exponent b u is the coefficient of p at u. If two exponents had the "
                + "same multiple, their coefficients would be added. On the lattice this does not happen for b at "
                + "least 1."),
            Theorem("linear-scale-law", "scaleLaw_linearRule_iff", "The scale law as an equation for polynomials",
                Rows(
                    Seq(Forall, Sp, Iota, Sp, Colon, Sp, Op("Type"), Comma, Sp, SemiSpace, F.Id("R"), Colon, Sp,
                        Op("CommRing"), Comma, Sp, SemiSpace, F.Id("b"), Sp, InMacro, Sp, N, Comma, Sp, SemiSpace,
                        D(1), Sp, Leq, Sp, F.Id("b"), Sp, Rightarrow),
                    Seq(Quad, Sp, Forall, Sp, F.Id("p"), Sp, InMacro, Sp, F.Id("R"), OpenBracket, Z, Caret, Iota,
                        CloseBracket, Comma, Sp, SemiSpace,
                        Fn("ScaleLaw", Seq(F.Id("F"), Underscore, F.Id("p")), F.Id("b")), Sp, Leftrightarrow, Sp,
                        F.Id("p"), Open, F.Id("x"), Close, Caret, F.Id("b"), Eq, F.Id("p"), Open, F.Id("x"), Caret,
                        F.Id("b"), Close)),
                AssessedProvenance.FromRepo(),
                "One step on f, enlarged by b, is multiplication of the enlarged f by p(x^b). The b steps on the "
                + "enlarged f are multiplication by the b-th power of p(x). So an equation between the two polynomials "
                + "gives the law, and the law says that multiplication by the difference r of the two polynomials sends "
                + "every enlarged configuration to zero.",
                "Suppose that r is not zero. It has finitely many terms, and among their exponents there is one, u, "
                + "that is maximal in the coordinatewise order. Take the configuration with the symbol 1 at the origin "
                + "and 0 at all other cells. Its enlargement is 1 on the cube of the cells with all coordinates from 0 "
                + "to b - 1, and 0 elsewhere. Read r times this enlargement at the cell u + (b - 1, ..., b - 1). The "
                + "term of r with the exponent w contributes only if u + (b - 1, ..., b - 1) - w lies in the cube. Then "
                + "no coordinate of w is smaller than that of u, and w = u because u is maximal. So the value at this "
                + "cell is the coefficient of r at u, which is not zero, a contradiction. The argument needs no "
                + "assumption on zero divisors in R and works for finitely or infinitely many coordinates."),
            Theorem("monomial-powers", "pow_eq_dilate_of_monomial", "Monomials satisfy the equation over every ring",
                Rows(
                    Seq(Forall, Sp, F.Id("G"), Colon, Sp, Op("AddCommMonoid"), Comma, Sp, SemiSpace, F.Id("R"), Colon,
                        Sp, Op("CommRing"), Comma, Sp, SemiSpace, F.Id("b"), Sp, InMacro, Sp, N, Comma, Sp, SemiSpace,
                        D(1), Sp, Leq, Sp, F.Id("b"), Sp, Rightarrow, Sp, Forall, Sp, F.Id("p"), Sp, InMacro, Sp,
                        F.Id("R"), OpenBracket, F.Id("G"), CloseBracket, Comma),
                    Seq(Quad, Sp, Open, F.Id("p"), Eq, D(0), Sp, Lor, Sp, Exists, Sp, F.Id("v"), Sp, InMacro, Sp,
                        F.Id("G"), Comma, Sp, SemiSpace, F.Id("c"), Sp, InMacro, Sp, F.Id("R"), Comma, Sp, SemiSpace,
                        F.Id("c"), Caret, Grp(F.Id("b"), Minus, D(1)), Eq, D(1), Sp, Land, Sp, F.Id("p"), Eq,
                        F.Id("c"), Sp, F.Id("x"), Caret, F.Id("v"), Close, Sp, Rightarrow, Sp, F.Id("p"), Open,
                        F.Id("x"), Close, Caret, F.Id("b"), Eq, F.Id("p"), Open, F.Id("x"), Caret, F.Id("b"), Close)),
                AssessedProvenance.FromRepo(),
                "The b-th power of c x^v is c^b x^(b v), and c^b = c. The next theorem shows that over an integral "
                + "domain there are no other solutions when b is at least 2 and not a power of the characteristic."),
            Theorem("domains-monomials", "scaleLaw_linearRule_iff_monomial", "Integral domains and scales foreign to the characteristic",
                Rows(
                    Seq(Forall, Sp, Iota, Sp, Colon, Sp, Op("Type"), Comma, Sp, SemiSpace, F.Id("R"), Colon, Sp,
                        Op("IntegralDomain"), Comma, Sp, SemiSpace, F.Id("b"), Sp, InMacro, Sp, N, Comma, Sp,
                        SemiSpace, D(2), Sp, Leq, Sp, F.Id("b"), Sp, Land, Sp, Open, Forall, Sp, F.Id("e"), Sp,
                        InMacro, Sp, N, Comma, Sp, SemiSpace, F.Id("b"), Sp, Neq, Sp, Fn("char", F.Id("R")), Caret,
                        F.Id("e"), Close, Sp, Rightarrow),
                    Seq(Quad, Sp, Forall, Sp, F.Id("p"), Sp, InMacro, Sp, F.Id("R"), OpenBracket, Z, Caret, Iota,
                        CloseBracket, Comma, Sp, SemiSpace,
                        Fn("ScaleLaw", Seq(F.Id("F"), Underscore, F.Id("p")), F.Id("b")), Sp, Leftrightarrow),
                    Seq(Quad, Sp, Quad, Sp, F.Id("p"), Eq, D(0), Sp, Lor, Sp, Exists, Sp, F.Id("v"), Sp, InMacro, Sp,
                        Z, Caret, Iota, Sp, Comma, Sp, SemiSpace, F.Id("c"), Sp, InMacro, Sp, F.Id("R"), Comma, Sp,
                        SemiSpace, F.Id("c"), Caret, Grp(F.Id("b"), Minus, D(1)), Eq, D(1), Sp, Land, Sp, F.Id("p"),
                        Eq, F.Id("c"), Sp, F.Id("x"), Caret, F.Id("v"))),
                AssessedProvenance.FromRepo(),
                "In characteristic zero the assumption on b holds for every b at least 2. So a linear rule over the "
                + "integers, the rational numbers or the complex numbers that looks the same at one scale is a shift, "
                + "multiplied by a root of unity, or zero.",
                "Order the exponents by a linear order that is compatible with addition, for instance "
                + "lexicographically after a well-ordering of the coordinates. Suppose first that the characteristic "
                + "does not divide b, and let v and w be the largest and the second largest exponent of p. The second "
                + "largest exponent in the b-th power of p is (b - 1) v + w, with a coefficient that is not zero. In "
                + "p(x^b) every exponent is a multiple of b, and the second largest one is b w. These exponents are "
                + "different, so p cannot have two terms. If b is q m, where q is a power of the characteristic and "
                + "m > 1 is prime to it, the same comparison is made with the q-th power of p."),
            Theorem("characteristic-coefficients", "scaleLaw_linearRule_iff_coeff", "Powers of the characteristic",
                Rows(
                    Seq(Forall, Sp, Iota, Sp, Colon, Sp, Op("Type"), Comma, Sp, SemiSpace, F.Id("l"), Sp, InMacro,
                        Sp, N, Comma, Sp, SemiSpace, F.Id("R"), Colon, Sp, Op("CommRing"), Comma, Sp, SemiSpace,
                        Fn("Prime", F.Id("l")), Sp, Land, Sp, Fn("char", F.Id("R")), Eq, F.Id("l"), Sp, Rightarrow),
                    Seq(Quad, Sp, Forall, Sp, F.Id("e"), Sp, InMacro, Sp, N, Comma, Sp, SemiSpace, F.Id("p"), Sp,
                        InMacro, Sp, F.Id("R"), OpenBracket, Z, Caret, Iota, CloseBracket, Comma, Sp, SemiSpace,
                        Fn("ScaleLaw", Seq(F.Id("F"), Underscore, F.Id("p")), Seq(F.Id("l"), Caret, F.Id("e"))), Sp,
                        Leftrightarrow, Sp, Forall, Sp, F.Id("v"), Sp, InMacro, Sp, Z, Caret, Iota, Sp, Comma, Sp,
                        SemiSpace, Open, F.Id("p"), Underscore, F.Id("v"), Close, Caret,
                        Grp(F.Id("l"), Caret, F.Id("e")), Eq, F.Id("p"), Underscore, F.Id("v"))),
                AssessedProvenance.FromRepo(AutomaticRules),
                "In characteristic l the l-th power of a sum is the sum of the l-th powers. So the power of p with "
                + "exponent l^e has the terms of p(x^(l^e)), with every coefficient raised to that power, and the "
                + "equation can be read coefficient by coefficient. The ring R need not be a domain.",
                "Over the field with l elements every coefficient satisfies the condition, so every linear rule "
                + "satisfies the scale law at all powers of l. That the condition is sufficient is a lemma of Allouche, "
                + "von Haeseler, Peitgen and Skordev for polynomials in one variable. The theorem adds that it is "
                + "necessary, and it allows several variables and negative exponents.")),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S1/Dynamics/Symbolic/BlockInflation/ScaleSets")),
        ]));

    private static DocumentBlock Definition(string id, string name, string title, StatementSource source,
        params string[] prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title), source,
            AssessedProvenance.FromRepo(), Blocks([.. prose.Select(text => Paragraph(Text(text)))]),
            DescribeRole.Definition);

    private static DocumentBlock Theorem(string id, string name, string title, Formula formula,
        AssessedProvenance provenance, params string[] prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(formula), provenance,
            Blocks([.. prose.Select(text => Paragraph(Text(text)))]), DescribeRole.Theorem);

    private static Formula Rows(params Formula[] rows) =>
        Disp(new Formula.Aligned([.. rows.Select(row => Seq(Amp, row))]));

    private static Formula N => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Z => Seq(Mathbb, Grp(F.Id("Z")));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Fn(string name, params Formula[] arguments) =>
        new Formula.Apply(Op(name), [.. arguments]);
}
