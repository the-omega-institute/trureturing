using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Dynamics.Symbolic.BlockInflation;

internal sealed class ResidueLinearRulesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Dynamics/Symbolic/BlockInflation/ResidueLinearRules.";

    private static readonly LibraryNoteRef AutomaticRules =
        LibraryNoteRef.Create("D5/L/RegularSequences/allouchehaeselerpeitgenskordev1996linear");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Over the integers modulo a prime power l^k, multiplication by p satisfies the scale law at a power "
            + "of l exactly when p is a monomial times an l^(k-1)-th power; at the other scales only monomials "
            + "remain.",
        H("Linear Rules Modulo a Prime Power"),
        Blocks(
            Paragraph(Text("Modulo 4, the rule with the polynomial 1 + x does not satisfy the scale law at 2: its square "
                + "is 1 + 2 x + x^2 and not 1 + x^2. But the rule with the polynomial (1 + x)^2 does. Its square "
                + "is 1 + 4 x + 6 x^2 + 4 x^3 + x^4, which is 1 + 2 x^2 + x^4 modulo 4, and this is the same "
                + "polynomial in x^2.")),
            Paragraph(Text("The example is general. The integers modulo l^k have nilpotent elements when k is at least 2, "
                + "and the law selects the polynomials that are, up to a monomial, powers with the exponent "
                + "l^(k-1). For k = 1 this is no condition, in agreement with the case of a field with l "
                + "elements.")),
            Theorem("prime-power-moduli", "scaleLaw_linearRule_zmod_iff_power", "Powers of the prime itself",
                Rows(
                    Seq(Forall, Sp, Iota, Sp, Colon, Sp, Op("Type"), Comma, Sp, SemiSpace, F.Id("l"), Comma, Sp,
                        F.Id("k"), Comma, Sp, F.Id("e"), Sp, InMacro, Sp, N, Comma, Sp, SemiSpace,
                        Fn("Prime", F.Id("l")), Sp, Land, Sp, F.Id("e"), Sp, Neq, Sp, D(0), Sp, Rightarrow),
                    Seq(Quad, Sp, Forall, Sp, F.Id("p"), Sp, InMacro, Sp, Open, Z, Slash, F.Id("l"), Caret, F.Id("k"),
                        Close, OpenBracket, Z, Caret, Iota, CloseBracket, Comma, Sp, SemiSpace,
                        Fn("ScaleLaw", Seq(F.Id("F"), Underscore, F.Id("p")), Seq(F.Id("l"), Caret, F.Id("e"))), Sp,
                        Leftrightarrow, Sp, Exists, Sp, F.Id("a"), Sp, InMacro, Sp, Z, Caret, Iota, Sp, Comma, Sp,
                        SemiSpace, F.Id("g"), Sp, InMacro, Sp, Open, Z, Slash, F.Id("l"), Caret, F.Id("k"), Close,
                        OpenBracket, Z, Caret, Iota, CloseBracket, Comma, Sp, SemiSpace, F.Id("p"), Eq, F.Id("x"),
                        Caret, F.Id("a"), Sp, F.Id("g"), Caret, Grp(F.Id("l"), Caret, Grp(F.Id("k"), Minus, D(1))))),
                AssessedProvenance.FromRepo(AutomaticRules),
                "The zero polynomial is the case g = 0. For k = 0 the ring is zero, the exponent k - 1 is read as 0, "
                + "and both sides are true. The condition does not depend on e. So the law at one power of l larger "
                + "than 1 gives the law at all powers of l.",
                "If p is a power of this kind, the law follows from the fact that two polynomials that agree modulo l "
                + "have equal powers with the exponent l^(k-1) modulo l^k. This half is known in one variable from work "
                + "on cellular automata and automatic sequences.",
                "For the converse, a solution is determined by its values modulo l, and it is itself a solution at "
                + "the scale l. The proof lifts the exponent one step at a time. Suppose that p is x^a times the power "
                + "of h with exponent l^j modulo l^(j+1), where j < k - 1. Applying the derivation that multiplies x^v "
                + "by a coordinate of v to the equation for p shows, modulo l, that this derivation maps h to a "
                + "constant multiple of h, for every coordinate. So all exponents of h modulo l lie in one class modulo "
                + "l, which means that h is a monomial times an l-th power modulo l, and the exponent rises from l^j to "
                + "l^(j+1)."),
            Theorem("other-scales", "scaleLaw_linearRule_zmod_iff_monomial", "The other scales",
                Rows(
                    Seq(Forall, Sp, Iota, Sp, Colon, Sp, Op("Type"), Comma, Sp, SemiSpace, F.Id("l"), Comma, Sp,
                        F.Id("k"), Comma, Sp, F.Id("b"), Sp, InMacro, Sp, N, Comma, Sp, SemiSpace,
                        Fn("Prime", F.Id("l")), Sp, Land, Sp, D(2), Sp, Leq, Sp, F.Id("b"), Sp, Land, Sp, Open,
                        Forall, Sp, F.Id("e"), Sp, InMacro, Sp, N, Comma, Sp, SemiSpace, F.Id("b"), Sp, Neq, Sp,
                        F.Id("l"), Caret, F.Id("e"), Close, Sp, Rightarrow),
                    Seq(Quad, Sp, Forall, Sp, F.Id("p"), Sp, InMacro, Sp, Open, Z, Slash, F.Id("l"), Caret, F.Id("k"),
                        Close, OpenBracket, Z, Caret, Iota, CloseBracket, Comma, Sp, SemiSpace,
                        Fn("ScaleLaw", Seq(F.Id("F"), Underscore, F.Id("p")), F.Id("b")), Sp, Leftrightarrow),
                    Seq(Quad, Sp, Quad, Sp, F.Id("p"), Eq, D(0), Sp, Lor, Sp, Exists, Sp, F.Id("v"), Sp, InMacro, Sp,
                        Z, Caret, Iota, Sp, Comma, Sp, SemiSpace, F.Id("c"), Sp, InMacro, Sp, Z, Slash, F.Id("l"),
                        Caret, F.Id("k"), Comma, Sp, SemiSpace, F.Id("c"), Caret, Grp(F.Id("b"), Minus, D(1)), Eq,
                        D(1), Sp, Land, Sp, F.Id("p"), Eq, F.Id("c"), Sp, F.Id("x"), Caret, F.Id("v"))),
                AssessedProvenance.FromRepo(),
                "Modulo l the theorem on integral domains applies, and p is zero or a monomial modulo l. If p is zero "
                + "modulo l, a high power of p is zero, and the law, used several times, gives p = 0. Otherwise p is a "
                + "monomial plus a remainder divisible by l. Let l^s be the exact power of l that divides the "
                + "remainder. Comparing the terms of order l^s on the two sides of the equation gives an exponent that "
                + "would have to be equal to the exponent of the monomial, so the remainder is zero."),
            Theorem("composite-moduli", "scaleLaw_linearRule_zmod_iff_primePow", "Composite moduli",
                Rows(
                    Seq(Forall, Sp, Iota, Sp, Colon, Sp, Op("Type"), Comma, Sp, SemiSpace, F.Id("n"), Comma, Sp,
                        F.Id("b"), Sp, InMacro, Sp, N, Comma, Sp, SemiSpace, F.Id("n"), Sp, Neq, Sp, D(0), Sp, Land,
                        Sp, D(1), Sp, Leq, Sp, F.Id("b"), Sp, Rightarrow),
                    Seq(Quad, Sp, Forall, Sp, F.Id("p"), Sp, InMacro, Sp, Open, Z, Slash, F.Id("n"), Close,
                        OpenBracket, Z, Caret, Iota, CloseBracket, Comma, Sp, SemiSpace,
                        Fn("ScaleLaw", Seq(F.Id("F"), Underscore, F.Id("p")), F.Id("b")), Sp, Leftrightarrow, Sp,
                        Forall, Sp, F.Id("l"), Sp, InMacro, Sp, N, Comma, Sp, SemiSpace, Fn("Prime", F.Id("l")), Sp,
                        Land, Sp, F.Id("l"), Sp, Mid, Sp, F.Id("n"), Sp, Rightarrow, Sp,
                        Fn("ScaleLaw", Seq(F.Id("F"), Underscore, Grp(F.Id("p"), Underscore, Grp(Open, F.Id("l"), Close))), F.Id("b"))),
                    Seq(Quad, Sp, Quad, Sp, Op("where"), Sp, Quad, Sp, F.Id("p"), Underscore,
                        Grp(Open, F.Id("l"), Close), Sp, InMacro, Sp, Open, Z, Slash, F.Id("l"), Caret,
                        Grp(F.Id("v"), Underscore, F.Id("l"), Open, F.Id("n"), Close), Close, OpenBracket, Z, Caret,
                        Iota, CloseBracket, Comma, Sp, Quad, Sp, F.Id("p"), Underscore, Grp(Open, F.Id("l"), Close),
                        Sp, Equiv, Sp, F.Id("p"), SemiSpace, Open, Op("mod"), SemiSpace, F.Id("l"), Caret,
                        Grp(F.Id("v"), Underscore, F.Id("l"), Open, F.Id("n"), Close), Close)),
                AssessedProvenance.FromRepo(),
                "Here v_l(n) is the exponent of the prime l in n, and p_(l) is p with all coefficients reduced modulo "
                + "that power of l. By the Chinese remainder theorem an equation modulo n is the conjunction of the "
                + "equations modulo the prime powers that divide n exactly.",
                "Together with the two theorems above this decides the law for every modulus. Modulo 6 and at b = 2, "
                + "for example, p may be any polynomial modulo 2, while modulo 3 it has to be zero or a monomial with "
                + "the coefficient 1.")),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S1/Dynamics/Symbolic/BlockInflation/ScaleSets")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S1/Dynamics/Symbolic/BlockInflation/LinearRules")),
        ]));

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
