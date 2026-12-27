using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.OrderFreeInnovations;

internal sealed class FourSquareClocksDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/LinearAlgebra/OrderFreeInnovations/FourSquareClocks.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For the dot product in dimensions four and eight, the sums over innovations that are invariant "
        + "under rearrangement come from functions that turn products of sums of squares into sums.",
        H("The dot product in dimensions four and eight"),
        Blocks(
            Paragraph(
                Text("Let "),
                M(F.Id("K")),
                Text(" be an ordered field, let "),
                M(F.Id("B")),
                Text(" be the dot product "),
                M(F.Id("x"), Sp, Cdot, Sp, F.Id("y")),
                Text(" on "),
                M(F.Id("K"), Caret, Grp(F.Id("n"))),
                Text(", and write "),
                M(F.Id("q"), Open, F.Id("x"), Close, Sp, Eq, Sp, F.Id("x"), Sp, Cdot, Sp, F.Id("x")),
                Text(". A sum of squares in an ordered field vanishes only if all squares vanish, so "),
                M(F.Id("q"), Open, F.Id("x"), Close, Sp, Neq, Sp, D(0)),
                Text(" for "),
                M(F.Id("x"), Sp, Neq, Sp, D(0)),
                Text(".")),
            Paragraph(
                Text("For a subspace "),
                M(F.Id("U")),
                Text(" of finite dimension, every vector "),
                M(F.Id("x")),
                Text(" is a sum of a vector of "),
                M(F.Id("U")),
                Text(" and a vector "),
                M(Op("res"), Underscore, Grp(F.Id("U")), Open, F.Id("x"), Close),
                Text(" orthogonal to "),
                M(F.Id("U")),
                Text(". The innovation of "),
                M(F.Id("x")),
                Text(" against "),
                M(F.Id("U")),
                Text(" is "),
                M(
                    F.Id("t"), Open, F.Id("x"), Sp, Mid, Sp, F.Id("U"), Close, Sp, Eq, Sp, F.Id("q"), Open, Op("res"),
                    Underscore, Grp(F.Id("U")), Open, F.Id("x"), Close, Close, Sp, Slash, Sp, F.Id("q"), Open,
                    F.Id("x"), Close),
                Text(", and it is zero for "),
                M(F.Id("x"), Sp, Eq, Sp, D(0)),
                Text(". For the dot product on a real space it is the square of the sine of the angle "
                    + "between "),
                M(F.Id("x")),
                Text(" and "),
                M(F.Id("U")),
                Text(". It measures which part of "),
                M(F.Id("x")),
                Text(" is new when "),
                M(F.Id("U")),
                Text(" is known.")),
            Paragraph(
                Text("Fix a nonzero vector "),
                M(F.Id("o")),
                Text(", the seed. A list "),
                M(
                    F.Id("L"), Sp, Eq, Sp, Open, F.Id("x"), Underscore, Grp(D(1)), Comma, Sp, Dot, Dot, Dot, Comma,
                    Sp, F.Id("x"), Underscore, Grp(F.Id("n")), Close),
                Text(" of vectors has the innovations "),
                M(
                    F.Id("t"), Underscore, Grp(F.Id("i")), Sp, Eq, Sp, F.Id("t"), Open, F.Id("x"), Underscore,
                    Grp(F.Id("i")), Sp, Mid, Sp, Langle, Sp, F.Id("o"), Comma, Sp, F.Id("x"), Underscore, Grp(D(1)),
                    Comma, Sp, Dot, Dot, Dot, Comma, Sp, F.Id("x"), Underscore, Grp(F.Id("i"), Minus, D(1)), Sp,
                    Rangle, Close),
                Text(", where the angle brackets denote the span. The list is called independent from "),
                M(F.Id("o")),
                Text(", written "),
                M(Op("I"), Open, F.Id("o"), Comma, Sp, F.Id("L"), Close),
                Text(", if "),
                M(
                    F.Id("o"), Comma, Sp, F.Id("x"), Underscore, Grp(D(1)), Comma, Sp, Dot, Dot, Dot, Comma, Sp,
                    F.Id("x"), Underscore, Grp(F.Id("n"))),
                Text(" are linearly independent. Its Gram ratio "),
                M(F.Id("D"), Underscore, Grp(F.Id("o")), Open, F.Id("L"), Close),
                Text(" is the determinant of the matrix of all products "),
                M(F.Id("B"), Open, F.Id("v"), Comma, Sp, F.Id("w"), Close),
                Text(" with "),
                M(F.Id("v"), Comma, Sp, F.Id("w")),
                Text(" in the list "),
                M(
                    F.Id("o"), Comma, Sp, F.Id("x"), Underscore, Grp(D(1)), Comma, Sp, Dot, Dot, Dot, Comma, Sp,
                    F.Id("x"), Underscore, Grp(F.Id("n"))),
                Text(", divided by "),
                M(
                    F.Id("q"), Open, F.Id("o"), Close, Sp, F.Id("q"), Open, F.Id("x"), Underscore, Grp(D(1)), Close,
                    Sp, Dot, Dot, Dot, Sp, F.Id("q"), Open, F.Id("x"), Underscore, Grp(F.Id("n")), Close),
                Text(". It does not depend on the order of the list.")),
            Paragraph(
                Text("Let "),
                M(F.Id("A")),
                Text(" be an abelian group, written additively, and let "),
                M(F.Id("f")),
                Text(" be a function from "),
                M(F.Id("K")),
                Text(" to "),
                M(F.Id("A")),
                Text(". The sum "),
                M(
                    F.Id("T"), Underscore, Grp(F.Id("f")), Open, F.Id("L"), Close, Sp, Eq, Sp, F.Id("f"), Open,
                    F.Id("t"), Underscore, Grp(D(1)), Close, Sp, Plus, Sp, Dot, Dot, Dot, Sp, Plus, Sp, F.Id("f"),
                    Open, F.Id("t"), Underscore, Grp(F.Id("n")), Close),
                Text(" usually depends on the order of the list, because each innovation does. Write "),
                M(F.Id("L"), Sp, Sim, Sp, F.Id("M")),
                Text(" if "),
                M(F.Id("M")),
                Text(" is a rearrangement of "),
                M(F.Id("L")),
                Text(", and "),
                M(Lvert, Sp, F.Id("L"), Sp, Rvert),
                Text(" for the length of "),
                M(F.Id("L")),
                Text(". The question is for which functions "),
                M(F.Id("f")),
                Text(" the sum is the same for all rearrangements.")),
            Paragraph(
                Text("An element of "),
                M(F.Id("K")),
                Text(" is called attained if it is nonzero and occurs as an innovation in some list of "
                    + "nonzero vectors. The set of attained elements is "),
                M(F.Id("S"), Underscore, Grp(F.Id("o"))),
                Text(".")),
            Theorem("attained_dotProduct_four", "Attained innovations in dimension four", AttainedDotProductFourFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The set does not depend on the seed. If "),
                    M(F.Id("x"), Sp, Eq, Sp, F.Id("w"), Sp, Plus, Sp, F.Id("r")),
                    Text(" with "),
                    M(F.Id("w"), Sp, InMacro, Sp, F.Id("U")),
                    Text(" and "),
                    M(F.Id("r")),
                    Text(" orthogonal to "),
                    M(F.Id("U")),
                    Text(", then the innovation of "),
                    M(F.Id("x")),
                    Text(" is "),
                    M(
                        D(1), Sp, Slash, Sp, Open, D(1), Sp, Plus, Sp, F.Id("q"), Open, F.Id("w"), Close, Sp, Slash,
                        Sp, F.Id("q"), Open, F.Id("r"), Close, Close),
                    Text(". In the four-square identity for "),
                    M(F.Id("q"), Open, F.Id("w"), Close, Sp, F.Id("q"), Open, F.Id("r"), Close),
                    Text(" one of the four squares is the square of "),
                    M(F.Id("w"), Sp, Cdot, Sp, F.Id("r"), Sp, Eq, Sp, D(0)),
                    Text(". So "),
                    M(
                        F.Id("q"), Open, F.Id("w"), Close, Sp, Slash, Sp, F.Id("q"), Open, F.Id("r"), Close, Sp, Eq,
                        Sp, F.Id("q"), Open, F.Id("w"), Close, Sp, F.Id("q"), Open, F.Id("r"), Close, Sp, Slash, Sp,
                        F.Id("q"), Open, F.Id("r"), Close, Caret, Grp(D(2))),
                    Text(" is a sum of three squares. Conversely, for given "),
                    M(F.Id("a"), Comma, Sp, F.Id("b"), Comma, Sp, F.Id("c")),
                    Text(" multiplication by "),
                    M(F.Id("o")),
                    Text(" in the quaternions produces vectors with this quotient."))),
            Theorem("dotProduct_orderFree_tfae", "Invariant sums in dimensions four and eight", DotProductOrderFreeTfaeFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The three conditions in the first part are equivalent. The function "),
                    M(Psi),
                    Text(" turns products of nonzero sums of "),
                    M(F.Id("n")),
                    Text(" squares into sums, and it is unique on these sums of squares. So the invariant "
                        + "sums correspond to a constant "),
                    M(F.Id("f"), Open, D(1), Close),
                    Text(" and a homomorphism from the group of nonzero sums of "),
                    M(F.Id("n")),
                    Text(" squares to "),
                    M(F.Id("A")),
                    Text(".")),
                Paragraph(
                    Text("The four-square and eight-square identities give compositions for the dot product. "
                        + "So the theorem is a case of the general theorem for forms with a composition, "
                        + "which also gives the uniqueness of "),
                    M(Psi),
                    Text("."))),
            Paragraph(
                Text("For "),
                M(F.Id("K"), Sp, Eq, Sp, Mathbb, Grp(F.Id("Q"))),
                Text(" let "),
                M(F.Id("v"), Underscore, Grp(D(2)), Open, F.Id("t"), Close),
                Text(" be the exponent of "),
                M(D(2)),
                Text(" in a nonzero rational number "),
                M(F.Id("t")),
                Text(". The last theorem gives an invariant sum with nonnegative integers as terms.")),
            Theorem("dyadicClock_four", "A sum with nonnegative integer terms", DyadicClockFourFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The right side shows that the sum is invariant under rearrangement of independent "
                        + "lists. The function is not constant on the attained innovations. The point is that "),
                    M(F.Id("v"), Underscore, Grp(D(2)), Open, F.Id("t"), Close, Sp, Geq, Sp, Minus, D(2)),
                    Text(" for every attained "),
                    M(F.Id("t")),
                    Text(". Write "),
                    M(
                        D(1), Sp, Slash, Sp, F.Id("t"), Sp, Eq, Sp, D(1), Sp, Plus, Sp, F.Id("a"), Caret, Grp(D(2)),
                        Sp, Plus, Sp, F.Id("b"), Caret, Grp(D(2)), Sp, Plus, Sp, F.Id("c"), Caret, Grp(D(2))),
                    Text(" and clear denominators. Four integer squares with sum divisible by "),
                    M(D(8)),
                    Text(" are all even, and dividing by "),
                    M(D(4)),
                    Text(" repeatedly shows that the exponent of "),
                    M(D(2)),
                    Text(" in "),
                    M(
                        D(1), Sp, Plus, Sp, F.Id("a"), Caret, Grp(D(2)), Sp, Plus, Sp, F.Id("b"), Caret, Grp(D(2)),
                        Sp, Plus, Sp, F.Id("c"), Caret, Grp(D(2))),
                    Text(" is at most "),
                    M(D(2)),
                    Text("."))))));

    private static DocumentBlock Theorem(
        string name, string title, Formula formula, AssessedProvenance provenance, params DocumentBlock[] text) =>
        Describe.Lean(DescribeId.Create(Slug(name)), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(Disp(formula)), provenance, Blocks(text), DescribeRole.Theorem);

    private static Inline M(params Formula[] items) => Math(In(Seq(items)));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static string Slug(string name) => "four-square-clocks-" + name.Replace('_', '-').ToLowerInvariant();

    private static Formula AttainedDotProductFourFormula() => Seq(
            Forall, Sp, F.Id("K"), Sp, Op("ordered"), Sp, Op("field"), Comma, Sp, Quad, Sp, Forall, Sp, F.Id("o"), Sp,
            InMacro, Sp, F.Id("K"), Caret, Grp(D(4)), Comma, Sp, Quad, Sp, F.Id("o"), Sp, Neq, Sp, D(0), Sp, Implies,
            Sp, F.Id("S"), Underscore, Grp(F.Id("o")), Sp, Eq, Sp, OpenBrace, Sp, F.Id("t"), Sp, InMacro, Sp,
            F.Id("K"), Sp, Mid, Sp, Exists, Sp, F.Id("a"), Comma, Sp, F.Id("b"), Comma, Sp, F.Id("c"), Sp, InMacro,
            Sp, F.Id("K"), Comma, Sp, Quad, Sp, F.Id("t"), Sp, Eq, Sp, Frac, Grp(D(1)), Grp(D(1), Sp, Plus, Sp,
            F.Id("a"), Caret, Grp(D(2)), Sp, Plus, Sp, F.Id("b"), Caret, Grp(D(2)), Sp, Plus, Sp, F.Id("c"), Caret,
            Grp(D(2))), Sp, CloseBrace);

    private static Formula DotProductOrderFreeTfaeFormula() => Seq(
            Forall, Sp, F.Id("K"), Sp, Op("ordered"), Sp, Op("field"), Comma, Sp, Quad, Sp, Forall, Sp, F.Id("n"), Sp,
            InMacro, Sp, OpenBrace, Sp, D(4), Comma, Sp, D(8), Sp, CloseBrace, Comma, Sp, Quad, Sp, Forall, Sp,
            F.Id("o"), Sp, InMacro, Sp, F.Id("K"), Caret, Grp(F.Id("n")), Comma, Sp, Quad, Sp, F.Id("o"), Sp, Neq, Sp,
            D(0), Sp, Implies, Sp, Forall, Sp, F.Id("f"), Sp, Colon, Sp, F.Id("K"), Sp, To, Sp, F.Id("A"), Comma, Sp,
            Quad, Sp, Open, Open, Forall, Sp, F.Id("L"), Comma, Sp, F.Id("M"), Sp, InMacro, Sp, Op("List"), Open,
            F.Id("K"), Caret, Grp(F.Id("n")), Close, Comma, Sp, Quad, Sp, Op("I"), Open, F.Id("o"), Comma, Sp,
            F.Id("L"), Close, Sp, Land, Sp, F.Id("L"), Sp, Sim, Sp, F.Id("M"), Sp, Implies, Sp, F.Id("T"), Underscore,
            Grp(F.Id("f")), Open, F.Id("L"), Close, Sp, Eq, Sp, F.Id("T"), Underscore, Grp(F.Id("f")), Open,
            F.Id("M"), Close, Close, Sp, Iff, Sp, Open, Forall, Sp, F.Id("x"), Comma, Sp, F.Id("z"), Sp, InMacro, Sp,
            F.Id("K"), Caret, Grp(F.Id("n")), Comma, Sp, Quad, Sp, Op("I"), Open, F.Id("o"), Comma, Sp, Open,
            F.Id("x"), Comma, Sp, F.Id("z"), Close, Close, Sp, Implies, Sp, F.Id("T"), Underscore, Grp(F.Id("f")),
            Open, Open, F.Id("x"), Comma, Sp, F.Id("z"), Close, Close, Sp, Eq, Sp, F.Id("T"), Underscore,
            Grp(F.Id("f")), Open, Open, F.Id("z"), Comma, Sp, F.Id("x"), Close, Close, Close, Sp, Iff, Sp, Open,
            Exists, Sp, Psi, Sp, Colon, Sp, F.Id("K"), Sp, To, Sp, F.Id("A"), Comma, Sp, Quad, Sp, Op("E"), Open, Psi,
            Close, Close, Close, Sp, Land, Sp, Open, Forall, Sp, Psi, Sp, Colon, Sp, F.Id("K"), Sp, To, Sp, F.Id("A"),
            Comma, Sp, Quad, Sp, Op("E"), Open, Psi, Close, Sp, Implies, Sp, Open, Forall, Sp, F.Id("L"), Sp, InMacro,
            Sp, Op("List"), Open, F.Id("K"), Caret, Grp(F.Id("n")), Close, Comma, Sp, Quad, Sp, Op("I"), Open,
            F.Id("o"), Comma, Sp, F.Id("L"), Close, Sp, Implies, Sp, F.Id("T"), Underscore, Grp(F.Id("f")), Open,
            F.Id("L"), Close, Sp, Eq, Sp, Lvert, Sp, F.Id("L"), Sp, Rvert, Sp, F.Id("f"), Open, D(1), Close, Sp, Plus,
            Sp, Psi, Open, F.Id("D"), Underscore, Grp(F.Id("o")), Open, F.Id("L"), Close, Close, Close, Sp, Land, Sp,
            Open, Forall, Sp, Varphi, Sp, Colon, Sp, F.Id("K"), Sp, To, Sp, F.Id("A"), Comma, Sp, Quad, Sp, Op("E"),
            Open, Varphi, Close, Sp, Implies, Sp, Forall, Sp, F.Id("x"), Sp, InMacro, Sp, F.Id("K"), Caret,
            Grp(F.Id("n")), Comma, Sp, Quad, Sp, F.Id("x"), Sp, Neq, Sp, D(0), Sp, Implies, Sp, Varphi, Open,
            F.Id("x"), Sp, Cdot, Sp, F.Id("x"), Close, Sp, Eq, Sp, Psi, Open, F.Id("x"), Sp, Cdot, Sp, F.Id("x"),
            Close, Close, Close, Sp, Quad, Sp, Open, Op("E"), Open, Psi, Close, Sp, Iff, Sp, Open, Forall, Sp,
            F.Id("x"), Comma, Sp, F.Id("y"), Sp, InMacro, Sp, F.Id("K"), Caret, Grp(F.Id("n")), Comma, Sp, Quad, Sp,
            F.Id("x"), Sp, Neq, Sp, D(0), Sp, Land, Sp, F.Id("y"), Sp, Neq, Sp, D(0), Sp, Implies, Sp, Psi, Open,
            Open, F.Id("x"), Sp, Cdot, Sp, F.Id("x"), Close, Open, F.Id("y"), Sp, Cdot, Sp, F.Id("y"), Close, Close,
            Sp, Eq, Sp, Psi, Open, F.Id("x"), Sp, Cdot, Sp, F.Id("x"), Close, Sp, Plus, Sp, Psi, Open, F.Id("y"), Sp,
            Cdot, Sp, F.Id("y"), Close, Close, Sp, Land, Sp, Open, Forall, Sp, F.Id("a"), Sp, InMacro, Sp, F.Id("S"),
            Underscore, Grp(F.Id("o")), Comma, Sp, Quad, Sp, F.Id("f"), Open, F.Id("a"), Close, Sp, Eq, Sp, F.Id("f"),
            Open, D(1), Close, Sp, Plus, Sp, Psi, Open, F.Id("a"), Close, Close, Close);

    private static Formula DyadicClockFourFormula() => Seq(
            Forall, Sp, F.Id("o"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("Q")), Caret, Grp(D(4)), Comma, Sp, Quad, Sp,
            F.Id("o"), Sp, Neq, Sp, D(0), Sp, Implies, Sp, Open, Forall, Sp, F.Id("t"), Sp, InMacro, Sp, F.Id("S"),
            Underscore, Grp(F.Id("o")), Comma, Sp, Quad, Sp, D(0), Sp, Leq, Sp, F.Id("f"), Open, F.Id("t"), Close,
            Close, Sp, Land, Sp, Open, D(1), Sp, InMacro, Sp, F.Id("S"), Underscore, Grp(F.Id("o")), Sp, Land, Sp,
            F.Id("f"), Open, D(1), Close, Sp, Eq, Sp, D(2), Close, Sp, Land, Sp, Open, Frac, Grp(D(3)), Grp(D(4)), Sp,
            InMacro, Sp, F.Id("S"), Underscore, Grp(F.Id("o")), Sp, Land, Sp, F.Id("f"), Open, Frac, Grp(D(3)),
            Grp(D(4)), Close, Sp, Eq, Sp, D(0), Close, Sp, Land, Sp, Open, Forall, Sp, F.Id("L"), Sp, InMacro, Sp,
            Op("List"), Open, Mathbb, Grp(F.Id("Q")), Caret, Grp(D(4)), Close, Comma, Sp, Quad, Sp, Op("I"), Open,
            F.Id("o"), Comma, Sp, F.Id("L"), Close, Sp, Implies, Sp, F.Id("T"), Underscore, Grp(F.Id("f")), Open,
            F.Id("L"), Close, Sp, Eq, Sp, D(2), Sp, Lvert, Sp, F.Id("L"), Sp, Rvert, Sp, Plus, Sp, F.Id("v"),
            Underscore, Grp(D(2)), Open, F.Id("D"), Underscore, Grp(F.Id("o")), Open, F.Id("L"), Close, Close, Close,
            Sp, Quad, Sp, Open, F.Id("f"), Open, D(0), Close, Sp, Eq, Sp, D(0), Comma, Sp, Quad, Sp, F.Id("f"), Open,
            F.Id("t"), Close, Sp, Eq, Sp, D(2), Sp, Plus, Sp, F.Id("v"), Underscore, Grp(D(2)), Open, F.Id("t"),
            Close, Sp, Op("for"), Sp, F.Id("t"), Sp, Neq, Sp, D(0), Close);
}
