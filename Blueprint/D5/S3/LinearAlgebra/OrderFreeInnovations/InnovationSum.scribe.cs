using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.OrderFreeInnovations;

internal sealed class InnovationSumDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/LinearAlgebra/OrderFreeInnovations/InnovationSum.";
    private static readonly LibraryNoteRef Wisniewska =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/wisniewska2025weierstrass");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sharp bounds for the sum of the innovations of a list of vectors in terms of their product, and "
        + "the exact set of values of the sum.",
        H("The sum of the innovations"),
        Blocks(
            Paragraph(
                Text("Let "),
                M(F.Id("V")),
                Text(" be a vector space over an ordered field "),
                M(F.Id("K")),
                Text(" with a symmetric bilinear form "),
                M(F.Id("B")),
                Text(" such that "),
                M(
                    F.Id("q"), Open, F.Id("x"), Close, Sp, Eq, Sp, F.Id("B"), Open, F.Id("x"), Comma, Sp, F.Id("x"),
                    Close),
                Text(" is positive for every "),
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
                Text("The product of the innovations is the Gram ratio "),
                M(F.Id("D"), Underscore, Grp(F.Id("o")), Open, F.Id("L"), Close),
                Text(" and does not depend on the order of the list. The sum "),
                M(
                    F.Id("T"), Open, F.Id("L"), Close, Sp, Eq, Sp, F.Id("t"), Underscore, Grp(D(1)), Sp, Plus, Sp,
                    Dot, Dot, Dot, Sp, Plus, Sp, F.Id("t"), Underscore, Grp(F.Id("n"))),
                Text(" does depend on it. The results below determine how much it can vary when the length "
                    + "and the Gram ratio are given.")),
            Theorem("sum_prod_bounds", "Sum and product of numbers", SumProdBoundsFormula(), AssessedProvenance.FromRepo(Wisniewska),
                Paragraph(
                    Text("For "),
                    M(F.Id("n"), Sp, Eq, Sp, D(0)),
                    Text(" the sum is "),
                    M(D(0)),
                    Text(", the product is "),
                    M(D(1)),
                    Text(", and both sides of the second inequality are "),
                    M(D(1)),
                    Text(". The first inequality is the Weierstrass product inequality. The cited paper "
                        + "states the first inequality for real numbers, without the case of equality. The "
                        + "second inequality is the classical inequality between the arithmetic and the "
                        + "geometric mean. The equality cases and the version for ordered fields are proved "
                        + "here.")),
                Paragraph(
                    Text("The first inequality follows by induction from "),
                    M(F.Id("s"), Sp, Plus, Sp, F.Id("t"), Sp, Leq, Sp, D(1), Sp, Plus, Sp, F.Id("s"), Sp, F.Id("t")),
                    Text(" for "),
                    M(F.Id("s"), Comma, Sp, F.Id("t"), Sp, Leq, Sp, D(1)),
                    Text(", which is "),
                    M(
                        D(0), Sp, Leq, Sp, Open, D(1), Sp, Minus, Sp, F.Id("s"), Close, Open, D(1), Sp, Minus, Sp,
                        F.Id("t"), Close),
                    Text(". The second one is stated without roots, so that it makes sense in every ordered "
                        + "field."))),
            Theorem("clock_id_bounds", "Bounds for the sum of the innovations", ClockIdBoundsFormula(), AssessedProvenance.FromRepo(Wisniewska),
                Paragraph(
                    Text("The innovations lie between "),
                    M(D(0)),
                    Text(" and "),
                    M(D(1)),
                    Text(" and their product is "),
                    M(F.Id("D"), Underscore, Grp(F.Id("o")), Open, F.Id("L"), Close),
                    Text(", so the preceding theorem applies. The upper bound is attained when all vectors "
                        + "except one are orthogonal to the previous ones. The lower bound for "),
                    M(F.Id("T"), Open, F.Id("L"), Close),
                    Text(" is attained when all innovations are equal."))),
            Theorem("clock_id_values", "Set of values of the sum", ClockIdValuesFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The theorem lists all triples of length, Gram ratio and sum. For given "),
                    M(F.Id("n")),
                    Text(" and "),
                    M(F.Id("D")),
                    Text(" both bounds are sharp, and every value between them occurs. For "),
                    M(F.Id("n"), Sp, Eq, Sp, D(0)),
                    Text(" the exponent "),
                    M(D(1), Sp, Slash, Sp, F.Id("n")),
                    Text(" is read as zero. The condition on "),
                    M(F.Id("s")),
                    Text(" is then "),
                    M(D(0), Sp, Leq, Sp, F.Id("s"), Sp, Leq, Sp, F.Id("D"), Sp, Minus, Sp, D(1)),
                    Text(", which leaves only "),
                    M(F.Id("D"), Sp, Eq, Sp, D(1)),
                    Text(" and "),
                    M(F.Id("s"), Sp, Eq, Sp, D(0)),
                    Text(". These are the values of the empty list.")),
                Paragraph(
                    Text("Over the real numbers all sequences of numbers in "),
                    M(Open, D(0), Comma, Sp, D(1), CloseBracket),
                    Text(" occur as innovations of independent lists. So the values of "),
                    M(F.Id("T"), Open, F.Id("L"), Close),
                    Text(" are the sums of all sequences of length "),
                    M(F.Id("n")),
                    Text(" in "),
                    M(Open, D(0), Comma, Sp, D(1), CloseBracket),
                    Text(" with product "),
                    M(F.Id("D")),
                    Text(". These sequences form a connected set, which contains the constant sequence and a "
                        + "sequence with at most one member different from "),
                    M(D(1)),
                    Text(". The sum therefore takes all values between the two bounds."))))));

    private static DocumentBlock Theorem(
        string name, string title, Formula formula, AssessedProvenance provenance, params DocumentBlock[] text) =>
        Describe.Lean(DescribeId.Create(Slug(name)), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(Disp(formula)), provenance, Blocks(text), DescribeRole.Theorem);

    private static Inline M(params Formula[] items) => Math(In(Seq(items)));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static string Slug(string name) => "innovation-sum-" + name.Replace('_', '-').ToLowerInvariant();

    private static Formula SumProdBoundsFormula() => Seq(
            Forall, Sp, F.Id("K"), Sp, Op("ordered"), Sp, Op("field"), Comma, Sp, Quad, Sp, Forall, Sp, F.Id("l"), Sp,
            Eq, Sp, Open, F.Id("t"), Underscore, Grp(D(1)), Comma, Sp, Dot, Dot, Dot, Comma, Sp, F.Id("t"),
            Underscore, Grp(F.Id("n")), Close, Sp, InMacro, Sp, Op("List"), Open, F.Id("K"), Close, Comma, Sp, Quad,
            Sp, Open, Open, Forall, Sp, F.Id("i"), Comma, Sp, Quad, Sp, D(0), Sp, Leq, Sp, F.Id("t"), Underscore,
            Grp(F.Id("i")), Sp, Leq, Sp, D(1), Close, Sp, Implies, Sp, Sum, Underscore, Grp(F.Id("i")), Sp, F.Id("t"),
            Underscore, Grp(F.Id("i")), Sp, Leq, Sp, F.Id("n"), Sp, Minus, Sp, D(1), Sp, Plus, Sp, Prod, Underscore,
            Grp(F.Id("i")), Sp, F.Id("t"), Underscore, Grp(F.Id("i")), Sp, Land, Sp, Open, Sum, Underscore,
            Grp(F.Id("i")), Sp, F.Id("t"), Underscore, Grp(F.Id("i")), Sp, Eq, Sp, F.Id("n"), Sp, Minus, Sp, D(1), Sp,
            Plus, Sp, Prod, Underscore, Grp(F.Id("i")), Sp, F.Id("t"), Underscore, Grp(F.Id("i")), Sp, Iff, Sp, Lvert,
            Sp, OpenBrace, Sp, F.Id("i"), Sp, Mid, Sp, F.Id("t"), Underscore, Grp(F.Id("i")), Sp, Neq, Sp, D(1), Sp,
            CloseBrace, Sp, Rvert, Sp, Leq, Sp, D(1), Close, Close, Sp, Land, Sp, Open, Open, Forall, Sp, F.Id("i"),
            Comma, Sp, Quad, Sp, D(0), Sp, Leq, Sp, F.Id("t"), Underscore, Grp(F.Id("i")), Close, Sp, Implies, Sp,
            Prod, Underscore, Grp(F.Id("i")), Sp, F.Id("t"), Underscore, Grp(F.Id("i")), Sp, Leq, Sp, Open, Frac,
            Grp(D(1)), Grp(F.Id("n")), Sp, Sum, Underscore, Grp(F.Id("i")), Sp, F.Id("t"), Underscore, Grp(F.Id("i")),
            Close, Caret, Grp(F.Id("n")), Sp, Land, Sp, Open, Prod, Underscore, Grp(F.Id("i")), Sp, F.Id("t"),
            Underscore, Grp(F.Id("i")), Sp, Eq, Sp, Open, Frac, Grp(D(1)), Grp(F.Id("n")), Sp, Sum, Underscore,
            Grp(F.Id("i")), Sp, F.Id("t"), Underscore, Grp(F.Id("i")), Close, Caret, Grp(F.Id("n")), Sp, Iff, Sp,
            Open, Forall, Sp, F.Id("i"), Comma, Sp, F.Id("j"), Comma, Sp, Quad, Sp, F.Id("t"), Underscore,
            Grp(F.Id("i")), Sp, Eq, Sp, F.Id("t"), Underscore, Grp(F.Id("j")), Close, Close, Close);

    private static Formula ClockIdBoundsFormula() => Seq(
            F.Id("K"), Sp, Op("ordered"), Sp, Implies, Sp, Forall, Sp, F.Id("B"), Sp, Colon, Sp, F.Id("V"), Sp, Times,
            Sp, F.Id("V"), Sp, To, Sp, F.Id("K"), Sp, Op("bilinear"), Comma, Sp, Op("symmetric"), Comma, Sp,
            Op("positive"), Comma, Sp, Quad, Sp, Forall, Sp, F.Id("o"), Sp, InMacro, Sp, F.Id("V"), Comma, Sp, Quad,
            Sp, F.Id("o"), Sp, Neq, Sp, D(0), Sp, Implies, Sp, Forall, Sp, F.Id("L"), Sp, Eq, Sp, Open, F.Id("x"),
            Underscore, Grp(D(1)), Comma, Sp, Dot, Dot, Dot, Comma, Sp, F.Id("x"), Underscore, Grp(F.Id("n")), Close,
            Sp, InMacro, Sp, Op("List"), Open, F.Id("V"), Close, Comma, Sp, Quad, Sp, F.Id("T"), Open, F.Id("L"),
            Close, Sp, Leq, Sp, F.Id("n"), Sp, Minus, Sp, D(1), Sp, Plus, Sp, F.Id("D"), Underscore, Grp(F.Id("o")),
            Open, F.Id("L"), Close, Sp, Land, Sp, Open, F.Id("T"), Open, F.Id("L"), Close, Sp, Eq, Sp, F.Id("n"), Sp,
            Minus, Sp, D(1), Sp, Plus, Sp, F.Id("D"), Underscore, Grp(F.Id("o")), Open, F.Id("L"), Close, Sp, Iff, Sp,
            Lvert, Sp, OpenBrace, Sp, F.Id("i"), Sp, Mid, Sp, F.Id("t"), Underscore, Grp(F.Id("i")), Sp, Neq, Sp,
            D(1), Sp, CloseBrace, Sp, Rvert, Sp, Leq, Sp, D(1), Close, Sp, Land, Sp, F.Id("D"), Underscore,
            Grp(F.Id("o")), Open, F.Id("L"), Close, Sp, Leq, Sp, Open, Frac, Grp(F.Id("T"), Open, F.Id("L"), Close),
            Grp(F.Id("n")), Close, Caret, Grp(F.Id("n")), Sp, Land, Sp, Open, F.Id("D"), Underscore, Grp(F.Id("o")),
            Open, F.Id("L"), Close, Sp, Eq, Sp, Open, Frac, Grp(F.Id("T"), Open, F.Id("L"), Close), Grp(F.Id("n")),
            Close, Caret, Grp(F.Id("n")), Sp, Iff, Sp, Open, Forall, Sp, F.Id("i"), Comma, Sp, F.Id("j"), Comma, Sp,
            Quad, Sp, F.Id("t"), Underscore, Grp(F.Id("i")), Sp, Eq, Sp, F.Id("t"), Underscore, Grp(F.Id("j")), Close,
            Close);

    private static Formula ClockIdValuesFormula() => Seq(
            F.Id("K"), Sp, Eq, Sp, Mathbb, Grp(F.Id("R")), Sp, Implies, Sp, Forall, Sp, F.Id("B"), Sp, Colon, Sp,
            F.Id("V"), Sp, Times, Sp, F.Id("V"), Sp, To, Sp, F.Id("K"), Sp, Op("bilinear"), Comma, Sp,
            Op("symmetric"), Comma, Sp, Op("positive"), Comma, Sp, Quad, Sp, Forall, Sp, F.Id("o"), Sp, InMacro, Sp,
            F.Id("V"), Comma, Sp, Quad, Sp, F.Id("o"), Sp, Neq, Sp, D(0), Sp, Implies, Sp, Forall, Sp, F.Id("n"), Sp,
            InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp, Forall, Sp, F.Id("D"), Comma, Sp, F.Id("s"), Sp,
            InMacro, Sp, Mathbb, Grp(F.Id("R")), Comma, Sp, Quad, Sp, Open, Exists, Sp, F.Id("L"), Sp, InMacro, Sp,
            Op("List"), Open, F.Id("V"), Close, Comma, Sp, Quad, Sp, Lvert, Sp, F.Id("L"), Sp, Rvert, Sp, Eq, Sp,
            F.Id("n"), Sp, Land, Sp, Op("I"), Open, F.Id("o"), Comma, Sp, F.Id("L"), Close, Sp, Land, Sp, F.Id("D"),
            Underscore, Grp(F.Id("o")), Open, F.Id("L"), Close, Sp, Eq, Sp, F.Id("D"), Sp, Land, Sp, F.Id("T"), Open,
            F.Id("L"), Close, Sp, Eq, Sp, F.Id("s"), Close, Sp, Iff, Sp, F.Id("n"), Sp, Plus, Sp, D(1), Sp, Leq, Sp,
            Op("dim"), Sp, F.Id("V"), Sp, Land, Sp, D(0), Sp, Lt, Sp, F.Id("D"), Sp, Leq, Sp, D(1), Sp, Land, Sp,
            F.Id("n"), Sp, F.Id("D"), Caret, Grp(D(1), Sp, Slash, Sp, F.Id("n")), Sp, Leq, Sp, F.Id("s"), Sp, Leq, Sp,
            F.Id("n"), Sp, Minus, Sp, D(1), Sp, Plus, Sp, F.Id("D"));
}
