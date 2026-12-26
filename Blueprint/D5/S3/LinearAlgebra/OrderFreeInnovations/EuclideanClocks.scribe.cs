using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.OrderFreeInnovations;

internal sealed class EuclideanClocksDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/LinearAlgebra/OrderFreeInnovations/EuclideanClocks.";
    private static readonly LibraryNoteRef Banach =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/banach1920additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Over a field such as the real numbers and in dimension at least three, the sums over innovations "
        + "that are invariant under rearrangement of independent lists are exactly those given by characters "
        + "of the positive elements.",
        H("Invariant sums over Euclidean fields"),
        Blocks(
            Paragraph(
                Text("Let "),
                M(F.Id("K")),
                Text(" be a field, let "),
                M(F.Id("V")),
                Text(" be a vector space over "),
                M(F.Id("K")),
                Text(", and let "),
                M(F.Id("B")),
                Text(" be a symmetric bilinear form on "),
                M(F.Id("V")),
                Text(". Write "),
                M(
                    F.Id("q"), Open, F.Id("x"), Close, Sp, Eq, Sp, F.Id("B"), Open, F.Id("x"), Comma, Sp, F.Id("x"),
                    Close),
                Text(". The form is called anisotropic if "),
                M(F.Id("q"), Open, F.Id("x"), Close, Sp, Neq, Sp, D(0)),
                Text(" for every "),
                M(F.Id("x"), Sp, Neq, Sp, D(0)),
                Text(". An example is the dot product on "),
                M(F.Id("K"), Caret, Grp(F.Id("n"))),
                Text(" over an ordered field, or a nonzero multiple of it. The space "),
                M(F.Id("V")),
                Text(" may have infinite dimension. All theorems below assume that "),
                M(F.Id("B")),
                Text(" is anisotropic.")),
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
                Text("Suppose that "),
                M(F.Id("K")),
                Text(" is an ordered field in which every nonnegative element is a square, for example the "
                    + "field of real numbers. Let "),
                M(F.Id("q"), Open, F.Id("x"), Close, Sp, Gt, Sp, D(0)),
                Text(" for every "),
                M(F.Id("x"), Sp, Neq, Sp, D(0)),
                Text(". Then every one-dimensional subspace contains a vector with "),
                M(F.Id("q"), Open, F.Id("x"), Close, Sp, Eq, Sp, D(1)),
                Text(", and lists of vectors can be constructed from orthonormal ones. The sign of "),
                M(F.Id("q")),
                Text(" is a normalisation. Over such a field an anisotropic form takes only positive or only "
                    + "negative values at nonzero vectors, and "),
                M(F.Id("B")),
                Text(" and "),
                M(Minus, F.Id("B")),
                Text(" have the same innovations.")),
            Paragraph(
                Text("The condition on the field is needed. For the dot product on "),
                M(Mathbb, Grp(F.Id("Q")), Caret, Grp(D(3))),
                Text(" the number "),
                M(D(1), Sp, Slash, Sp, D(8)),
                Text(" is not an innovation, since "),
                M(D(7)),
                Text(" is not a sum of three rational squares. So the value "),
                M(F.Id("f"), Open, D(1), Sp, Slash, Sp, D(8), Close),
                Text(" has no influence on the sums there. The condition "),
                M(D(3), Sp, Leq, Sp, Op("dim"), Sp, F.Id("V")),
                Text(" in the last three theorems is needed as well. In dimension two there are no linked "
                    + "pairs, and an independent list has at most one vector. Then every function "),
                M(F.Id("f")),
                Text(" gives an invariant sum, also "),
                M(F.Id("f"), Open, F.Id("t"), Close, Sp, Eq, Sp, F.Id("t")),
                Text(", for which "),
                M(F.Id("f"), Sp, Minus, Sp, F.Id("f"), Open, D(1), Close),
                Text(" does not turn products into sums.")),
            Theorem("exists_innovations_eq_iff", "Every sequence of innovations occurs", ExistsInnovationsEqIffFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Here "),
                    M(
                        F.Id("t"), Underscore, Grp(F.Id("K"), Sp, F.Id("o")), Open, F.Id("L"), Close, Sp, Eq, Sp,
                        Open, F.Id("t"), Underscore, Grp(D(1)), Comma, Sp, Dot, Dot, Dot, Comma, Sp, F.Id("t"),
                        Underscore, Grp(F.Id("n")), Close),
                    Text(" is the list of the innovations of "),
                    M(F.Id("L")),
                    Text(", and "),
                    M(F.Id("S"), Underscore, Grp(F.Id("o"))),
                    Text(" is the set of all nonzero elements that occur as an innovation in some list of "
                        + "nonzero vectors. The dimension may be infinite. The bound on the length is "
                        + "necessary, because "),
                    M(F.Id("L")),
                    Text(" and "),
                    M(F.Id("o")),
                    Text(" together are "),
                    M(F.Id("n"), Sp, Plus, Sp, D(1)),
                    Text(" independent vectors.")),
                Paragraph(
                    Text("Choose an orthonormal sequence "),
                    M(
                        F.Id("b"), Underscore, Grp(D(0)), Comma, Sp, F.Id("b"), Underscore, Grp(D(1)), Comma, Sp, Dot,
                        Dot, Dot, Comma, Sp, F.Id("b"), Underscore, Grp(F.Id("n"))),
                    Text(" with "),
                    M(F.Id("b"), Underscore, Grp(D(0))),
                    Text(" a multiple of "),
                    M(F.Id("o")),
                    Text(", and put "),
                    M(
                        F.Id("x"), Underscore, Grp(F.Id("i")), Sp, Eq, Sp, Alpha, Underscore, Grp(F.Id("i")), Sp,
                        F.Id("b"), Underscore, Grp(D(0)), Sp, Plus, Sp, Beta, Underscore, Grp(F.Id("i")), Sp,
                        F.Id("b"), Underscore, Grp(F.Id("i"))),
                    Text(", where the squares of "),
                    M(Alpha, Underscore, Grp(F.Id("i"))),
                    Text(" and "),
                    M(Beta, Underscore, Grp(F.Id("i"))),
                    Text(" are "),
                    M(D(1), Sp, Minus, Sp, F.Id("c"), Underscore, Grp(F.Id("i"))),
                    Text(" and "),
                    M(F.Id("c"), Underscore, Grp(F.Id("i"))),
                    Text(". The residual of "),
                    M(F.Id("x"), Underscore, Grp(F.Id("i"))),
                    Text(" is "),
                    M(Beta, Underscore, Grp(F.Id("i")), Sp, F.Id("b"), Underscore, Grp(F.Id("i"))),
                    Text(", so its innovation is "),
                    M(F.Id("c"), Underscore, Grp(F.Id("i"))),
                    Text(". The innovations are therefore independent coordinates of a list."))),
            Theorem("linked_iff_mem_Ioc", "All pairs are linked", LinkedIffMemIocFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The relation "),
                    M(Op("Lk"), Underscore, Grp(F.Id("o")), Open, F.Id("a"), Comma, Sp, F.Id("s"), Close),
                    Text(" means that there are a subspace "),
                    M(F.Id("U")),
                    Text(" of finite dimension with "),
                    M(F.Id("o"), Sp, InMacro, Sp, F.Id("U")),
                    Text(", a vector "),
                    M(F.Id("x")),
                    Text(" outside "),
                    M(F.Id("U")),
                    Text(", and a vector "),
                    M(F.Id("p")),
                    Text(" orthogonal to "),
                    M(F.Id("U")),
                    Text(" and outside "),
                    M(F.Id("U"), Sp, Plus, Sp, F.Id("K"), Sp, F.Id("x")),
                    Text(", such that "),
                    M(F.Id("a"), Sp, Eq, Sp, F.Id("t"), Open, F.Id("x"), Sp, Mid, Sp, F.Id("U"), Close),
                    Text(" and "),
                    M(
                        F.Id("s"), Sp, Eq, Sp, F.Id("t"), Open, F.Id("p"), Sp, Mid, Sp, F.Id("U"), Sp, Plus, Sp,
                        F.Id("K"), Sp, F.Id("x"), Close),
                    Text(". It is the relation on which an invariant sum has to satisfy a functional "
                        + "equation. Three dimensions suffice. Let "),
                    M(F.Id("U")),
                    Text(" be the line of "),
                    M(F.Id("o")),
                    Text(" and choose "),
                    M(F.Id("x")),
                    Text(" in the plane of "),
                    M(F.Id("b"), Underscore, Grp(D(0)), Comma, Sp, F.Id("b"), Underscore, Grp(D(1))),
                    Text(" and "),
                    M(F.Id("p")),
                    Text(" in the plane of "),
                    M(F.Id("b"), Underscore, Grp(D(1)), Comma, Sp, F.Id("b"), Underscore, Grp(D(2))),
                    Text("."))),
            Theorem("euclidean_orderFree_iff", "Invariant sums are given by characters", EuclideanOrderFreeIffFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The set "),
                    M(F.Id("P")),
                    Text(" is a group under multiplication, and a homomorphism satisfies "),
                    M(
                        Psi, Open, F.Id("a"), Sp, F.Id("b"), Close, Sp, Eq, Sp, Psi, Open, F.Id("a"), Close, Sp, Plus,
                        Sp, Psi, Open, F.Id("b"), Close),
                    Text(". The condition "),
                    M(D(0), Sp, Lt, Sp, F.Id("D"), Underscore, Grp(F.Id("o")), Open, F.Id("L"), Close),
                    Text(" means that "),
                    M(F.Id("L")),
                    Text(" is independent from "),
                    M(F.Id("o")),
                    Text(". So over these fields an invariant sum is determined by the length and the Gram "
                        + "ratio, and there are no exceptional sums as over smaller fields.")),
                Paragraph(
                    Text("Since all pairs of elements of the interval from "),
                    M(D(0)),
                    Text(" to "),
                    M(D(1)),
                    Text(" are linked, the invariance of "),
                    M(F.Id("T"), Underscore, Grp(F.Id("f"))),
                    Text(" is equivalent to "),
                    M(
                        Psi, Open, F.Id("a"), Sp, F.Id("s"), Close, Sp, Eq, Sp, Psi, Open, F.Id("a"), Close, Sp, Plus,
                        Sp, Psi, Open, F.Id("s"), Close),
                    Text(" for "),
                    M(Psi, Sp, Eq, Sp, F.Id("f"), Sp, Minus, Sp, F.Id("f"), Open, D(1), Close),
                    Text(" on this interval. Such a function extends in exactly one way to "),
                    M(F.Id("P")),
                    Text(" by "),
                    M(
                        Psi, Open, D(1), Sp, Slash, Sp, F.Id("a"), Close, Sp, Eq, Sp, Minus, Sp, Psi, Open, F.Id("a"),
                        Close),
                    Text(". The formula for "),
                    M(F.Id("T"), Underscore, Grp(F.Id("f")), Open, F.Id("L"), Close),
                    Text(" follows because the product of the innovations is "),
                    M(F.Id("D"), Underscore, Grp(F.Id("o")), Open, F.Id("L"), Close),
                    Text(". No continuity is assumed, so "),
                    M(Psi),
                    Text(" can be irregular."))),
            Theorem("real_orderFree_iff_log", "Measurable functions on the real numbers", RealOrderFreeIffLogFormula(), AssessedProvenance.FromRepo(Banach),
                Paragraph(
                    Text("Measurable refers to Lebesgue measure and allows changes on a set of measure zero. "
                        + "Every function that is monotone on the interval is measurable there, so the "
                        + "theorem covers all monotone functions. Without measurability there are more "
                        + "choices, because by the axiom of choice there are additive functions on the real "
                        + "numbers that are not linear. Up to the constant "),
                    M(F.Id("f"), Open, D(1), Close),
                    Text(" and a factor, the logarithm of the innovation is the only measurable choice. Its "
                        + "sum is the logarithm of the Gram ratio.")),
                Paragraph(
                    Text("By the preceding theorem "),
                    M(
                        F.Id("f"), Open, F.Id("t"), Close, Sp, Minus, Sp, F.Id("f"), Open, D(1), Close, Sp, Eq, Sp,
                        Psi, Open, F.Id("t"), Close),
                    Text(" on the interval, so "),
                    M(F.Id("u"), Sp, Mapsto, Sp, Psi, Open, F.Id("e"), Caret, Grp(F.Id("u")), Close),
                    Text(" is a measurable additive function on the real numbers. Banach and Sierpiński "
                        + "proved in 1920 that such a function is continuous, hence linear."))))));

    private static DocumentBlock Theorem(
        string name, string title, Formula formula, AssessedProvenance provenance, params DocumentBlock[] text) =>
        Describe.Lean(DescribeId.Create(Slug(name)), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(Disp(formula)), provenance, Blocks(text), DescribeRole.Theorem);

    private static Inline M(params Formula[] items) => Math(In(Seq(items)));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static string Slug(string name) => "euclidean-clocks-" + name.Replace('_', '-').ToLowerInvariant();

    private static Formula ExistsInnovationsEqIffFormula() => Seq(
            F.Id("K"), Sp, Op("ordered"), Comma, Sp, Quad, Sp, Open, Forall, Sp, F.Id("a"), Sp, InMacro, Sp,
            F.Id("K"), Comma, Sp, Quad, Sp, D(0), Sp, Leq, Sp, F.Id("a"), Sp, Implies, Sp, F.Id("a"), Sp,
            Op("square"), Close, Sp, Implies, Sp, Forall, Sp, F.Id("B"), Sp, Colon, Sp, F.Id("V"), Sp, Times, Sp,
            F.Id("V"), Sp, To, Sp, F.Id("K"), Sp, Op("bilinear"), Comma, Sp, Op("symmetric"), Comma, Sp,
            Op("positive"), Comma, Sp, Quad, Sp, Forall, Sp, F.Id("o"), Sp, InMacro, Sp, F.Id("V"), Comma, Sp, Quad,
            Sp, F.Id("o"), Sp, Neq, Sp, D(0), Sp, Implies, Sp, Open, Forall, Sp, F.Id("c"), Sp, Eq, Sp, Open,
            F.Id("c"), Underscore, Grp(D(1)), Comma, Sp, Dot, Dot, Dot, Comma, Sp, F.Id("c"), Underscore,
            Grp(F.Id("n")), Close, Sp, InMacro, Sp, Op("List"), Open, F.Id("K"), Close, Comma, Sp, Quad, Sp, Open,
            Exists, Sp, F.Id("L"), Sp, InMacro, Sp, Op("List"), Open, F.Id("V"), Close, Comma, Sp, Quad, Sp, Op("I"),
            Open, F.Id("o"), Comma, Sp, F.Id("L"), Close, Sp, Land, Sp, F.Id("t"), Underscore, Grp(F.Id("K"), Sp,
            F.Id("o")), Open, F.Id("L"), Close, Sp, Eq, Sp, F.Id("c"), Close, Sp, Iff, Sp, F.Id("n"), Sp, Plus, Sp,
            D(1), Sp, Leq, Sp, Op("dim"), Sp, F.Id("V"), Sp, Land, Sp, Open, Forall, Sp, F.Id("t"), Sp, InMacro, Sp,
            F.Id("c"), Comma, Sp, Quad, Sp, D(0), Sp, Lt, Sp, F.Id("t"), Sp, Leq, Sp, D(1), Close, Close, Sp, Land,
            Sp, Open, F.Id("S"), Underscore, Grp(F.Id("o")), Sp, Eq, Sp, OpenBrace, Sp, F.Id("a"), Sp, InMacro, Sp,
            F.Id("K"), Sp, Mid, Sp, D(0), Sp, Lt, Sp, F.Id("a"), Sp, Leq, Sp, D(1), Sp, CloseBrace, Sp, Iff, Sp, D(2),
            Sp, Leq, Sp, Op("dim"), Sp, F.Id("V"), Close);

    private static Formula LinkedIffMemIocFormula() => Seq(
            F.Id("K"), Sp, Op("ordered"), Comma, Sp, Quad, Sp, Open, Forall, Sp, F.Id("a"), Sp, InMacro, Sp,
            F.Id("K"), Comma, Sp, Quad, Sp, D(0), Sp, Leq, Sp, F.Id("a"), Sp, Implies, Sp, F.Id("a"), Sp,
            Op("square"), Close, Sp, Implies, Sp, Forall, Sp, F.Id("B"), Sp, Colon, Sp, F.Id("V"), Sp, Times, Sp,
            F.Id("V"), Sp, To, Sp, F.Id("K"), Sp, Op("bilinear"), Comma, Sp, Op("symmetric"), Comma, Sp,
            Op("positive"), Comma, Sp, Quad, Sp, Forall, Sp, F.Id("o"), Sp, InMacro, Sp, F.Id("V"), Comma, Sp, Quad,
            Sp, F.Id("o"), Sp, Neq, Sp, D(0), Sp, Implies, Sp, D(3), Sp, Leq, Sp, Op("dim"), Sp, F.Id("V"), Sp,
            Implies, Sp, Forall, Sp, F.Id("a"), Comma, Sp, F.Id("s"), Sp, InMacro, Sp, F.Id("K"), Comma, Sp, Quad, Sp,
            Op("Lk"), Underscore, Grp(F.Id("o")), Open, F.Id("a"), Comma, Sp, F.Id("s"), Close, Sp, Iff, Sp, Open,
            D(0), Sp, Lt, Sp, F.Id("a"), Sp, Leq, Sp, D(1), Sp, Land, Sp, D(0), Sp, Lt, Sp, F.Id("s"), Sp, Leq, Sp,
            D(1), Close);

    private static Formula EuclideanOrderFreeIffFormula() => Seq(
            F.Id("K"), Sp, Op("ordered"), Comma, Sp, Quad, Sp, Open, Forall, Sp, F.Id("a"), Sp, InMacro, Sp,
            F.Id("K"), Comma, Sp, Quad, Sp, D(0), Sp, Leq, Sp, F.Id("a"), Sp, Implies, Sp, F.Id("a"), Sp,
            Op("square"), Close, Sp, Implies, Sp, Forall, Sp, F.Id("B"), Sp, Colon, Sp, F.Id("V"), Sp, Times, Sp,
            F.Id("V"), Sp, To, Sp, F.Id("K"), Sp, Op("bilinear"), Comma, Sp, Op("symmetric"), Comma, Sp,
            Op("positive"), Comma, Sp, Quad, Sp, Forall, Sp, F.Id("o"), Sp, InMacro, Sp, F.Id("V"), Comma, Sp, Quad,
            Sp, F.Id("o"), Sp, Neq, Sp, D(0), Sp, Implies, Sp, D(3), Sp, Leq, Sp, Op("dim"), Sp, F.Id("V"), Sp,
            Implies, Sp, Forall, Sp, F.Id("f"), Sp, Colon, Sp, F.Id("K"), Sp, To, Sp, F.Id("A"), Comma, Sp, Quad, Sp,
            Open, Open, Forall, Sp, F.Id("L"), Comma, Sp, F.Id("M"), Sp, InMacro, Sp, Op("List"), Open, F.Id("V"),
            Close, Comma, Sp, Quad, Sp, Op("I"), Open, F.Id("o"), Comma, Sp, F.Id("L"), Close, Sp, Land, Sp,
            F.Id("L"), Sp, Sim, Sp, F.Id("M"), Sp, Implies, Sp, F.Id("T"), Underscore, Grp(F.Id("f")), Open,
            F.Id("L"), Close, Sp, Eq, Sp, F.Id("T"), Underscore, Grp(F.Id("f")), Open, F.Id("M"), Close, Close, Sp,
            Iff, Sp, Exists, Bang, Sp, Psi, Sp, Colon, Sp, F.Id("P"), Sp, To, Sp, F.Id("A"), Sp, Op("homomorphism"),
            Comma, Sp, Quad, Sp, Forall, Sp, F.Id("t"), Sp, InMacro, Sp, F.Id("P"), Comma, Sp, Quad, Sp, F.Id("t"),
            Sp, Leq, Sp, D(1), Sp, Implies, Sp, F.Id("f"), Open, F.Id("t"), Close, Sp, Eq, Sp, F.Id("f"), Open, D(1),
            Close, Sp, Plus, Sp, Psi, Open, F.Id("t"), Close, Close, Sp, Land, Sp, Open, Forall, Sp, Psi, Sp, Colon,
            Sp, F.Id("P"), Sp, To, Sp, F.Id("A"), Sp, Op("homomorphism"), Comma, Sp, Quad, Sp, Open, Forall, Sp,
            F.Id("t"), Sp, InMacro, Sp, F.Id("P"), Comma, Sp, Quad, Sp, F.Id("t"), Sp, Leq, Sp, D(1), Sp, Implies, Sp,
            F.Id("f"), Open, F.Id("t"), Close, Sp, Eq, Sp, F.Id("f"), Open, D(1), Close, Sp, Plus, Sp, Psi, Open,
            F.Id("t"), Close, Close, Sp, Implies, Sp, Forall, Sp, F.Id("L"), Sp, InMacro, Sp, Op("List"), Open,
            F.Id("V"), Close, Comma, Sp, Quad, Sp, D(0), Sp, Lt, Sp, F.Id("D"), Underscore, Grp(F.Id("o")), Open,
            F.Id("L"), Close, Sp, Implies, Sp, F.Id("T"), Underscore, Grp(F.Id("f")), Open, F.Id("L"), Close, Sp, Eq,
            Sp, Lvert, Sp, F.Id("L"), Sp, Rvert, Sp, F.Id("f"), Open, D(1), Close, Sp, Plus, Sp, Psi, Open, F.Id("D"),
            Underscore, Grp(F.Id("o")), Open, F.Id("L"), Close, Close, Close, Sp, Quad, Sp, Open, F.Id("P"), Sp, Eq,
            Sp, OpenBrace, Sp, F.Id("a"), Sp, InMacro, Sp, F.Id("K"), Sp, Mid, Sp, D(0), Sp, Lt, Sp, F.Id("a"), Sp,
            CloseBrace, Close);

    private static Formula RealOrderFreeIffLogFormula() => Seq(
            F.Id("K"), Sp, Eq, Sp, Mathbb, Grp(F.Id("R")), Sp, Implies, Sp, Forall, Sp, F.Id("B"), Sp, Colon, Sp,
            F.Id("V"), Sp, Times, Sp, F.Id("V"), Sp, To, Sp, F.Id("K"), Sp, Op("bilinear"), Comma, Sp,
            Op("symmetric"), Comma, Sp, Op("positive"), Comma, Sp, Quad, Sp, Forall, Sp, F.Id("o"), Sp, InMacro, Sp,
            F.Id("V"), Comma, Sp, Quad, Sp, F.Id("o"), Sp, Neq, Sp, D(0), Sp, Implies, Sp, D(3), Sp, Leq, Sp,
            Op("dim"), Sp, F.Id("V"), Sp, Implies, Sp, Forall, Sp, F.Id("f"), Sp, Colon, Sp, Mathbb, Grp(F.Id("R")),
            Sp, To, Sp, Mathbb, Grp(F.Id("R")), Comma, Sp, Quad, Sp, F.Id("f"), Sp, Op("measurable"), Sp, Op("on"),
            Sp, Open, D(0), Comma, Sp, D(1), CloseBracket, Sp, Implies, Sp, Open, Open, Forall, Sp, F.Id("L"), Comma,
            Sp, F.Id("M"), Sp, InMacro, Sp, Op("List"), Open, F.Id("V"), Close, Comma, Sp, Quad, Sp, Op("I"), Open,
            F.Id("o"), Comma, Sp, F.Id("L"), Close, Sp, Land, Sp, F.Id("L"), Sp, Sim, Sp, F.Id("M"), Sp, Implies, Sp,
            F.Id("T"), Underscore, Grp(F.Id("f")), Open, F.Id("L"), Close, Sp, Eq, Sp, F.Id("T"), Underscore,
            Grp(F.Id("f")), Open, F.Id("M"), Close, Close, Sp, Iff, Sp, Open, Exists, Sp, F.Id("c"), Sp, InMacro, Sp,
            Mathbb, Grp(F.Id("R")), Comma, Sp, Quad, Sp, Forall, Sp, F.Id("t"), Sp, InMacro, Sp, Open, D(0), Comma,
            Sp, D(1), CloseBracket, Comma, Sp, Quad, Sp, F.Id("f"), Open, F.Id("t"), Close, Sp, Eq, Sp, F.Id("f"),
            Open, D(1), Close, Sp, Plus, Sp, F.Id("c"), Sp, Log, Sp, F.Id("t"), Close, Close, Sp, Land, Sp, Open,
            Forall, Sp, F.Id("c"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("R")), Comma, Sp, Quad, Sp, Open, Forall, Sp,
            F.Id("t"), Sp, InMacro, Sp, Open, D(0), Comma, Sp, D(1), CloseBracket, Comma, Sp, Quad, Sp, F.Id("f"),
            Open, F.Id("t"), Close, Sp, Eq, Sp, F.Id("f"), Open, D(1), Close, Sp, Plus, Sp, F.Id("c"), Sp, Log, Sp,
            F.Id("t"), Close, Sp, Implies, Sp, Forall, Sp, F.Id("L"), Sp, InMacro, Sp, Op("List"), Open, F.Id("V"),
            Close, Comma, Sp, Quad, Sp, Op("I"), Open, F.Id("o"), Comma, Sp, F.Id("L"), Close, Sp, Implies, Sp,
            F.Id("T"), Underscore, Grp(F.Id("f")), Open, F.Id("L"), Close, Sp, Eq, Sp, Lvert, Sp, F.Id("L"), Sp,
            Rvert, Sp, F.Id("f"), Open, D(1), Close, Sp, Plus, Sp, F.Id("c"), Sp, Log, Sp, F.Id("D"), Underscore,
            Grp(F.Id("o")), Open, F.Id("L"), Close, Close);
}
