using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.VisibleDimension;

internal sealed class AttainedValuesDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Combinatorics/SpectralGraph/VisibleDimension/AttainedValues.";

    private static readonly Formula
        e = F.Id("e"), g = F.Id("g"), i = F.Id("i"), K = F.Id("K"), m = F.Id("m"), r = F.Id("r"),
        T = F.Id("T"), v = F.Id("v"), w = F.Id("w"), x = F.Id("x"), y = F.Id("y"), z = F.Id("z");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "On 2^r m points, with m odd, translation-invariant symmetric matrices attain every visible "
        + "dimension from one to 2^(r-1) (m+1), and an explicit weight attains the largest value.",
        H("Attaining the Bound for Every Order"),
        Blocks(
            Paragraph(Text("Every positive integer N is a product 2^r m with m odd. If a symmetry group acts "
                + "transitively on N points, no vertex of an invariant real symmetric matrix sees more than "
                + "2^r (m+1)/2 dimensions. This section shows that the bound is reached for every N, already "
                + "by matrices that are invariant under the translations of the abelian group F_2^r x Z/m.")),
            Paragraph(Text("The largest value needs 2^r simple eigenvalues, while all others are double. On the cyclic "
                + "group Z/m the weight 1 at the elements 1 and -1 gives the eigenvalues 2 cos(2 pi j/m), of "
                + "which one is simple and all others are double. The factor F_2^r is used to shift this list "
                + "by 2^r different numbers. They are chosen so far apart that the shifted lists do not meet.")),
            Paragraph(Text("The matrix T_w has the entries w(y - x), and v_x(K) is the dimension of the span of "
                + "delta_x, K delta_x, K^2 delta_x and so on. The unit vectors of F_2^r are e_0, ..., "
                + "e_(r-1).")),
            Definition("extremal-weight", "extremalWeight",
                "The extremal weight",
                Rows(
                    Seq(Forall, Open, r, Comma, m, Colon, Naturals, Close, Open, z, Colon, Sup(Sub(Field, D(2)),
                        r), Times, Sp, Integers, Slash, m, Close, Comma),
                    Indent(Sub(w, Seq(r, Comma, m)), Open, z, Close, Eq, Sub(Sum, Seq(i, Sp, InMacro, Sp,
                        Fn("Fin", r))), D(3), Cdot, Sp, Sup(D(2), i), Cdot, OpenBracket, z, Eq, Open, Sub(e, i),
                        Comma, D(0), Close, CloseBracket, Plus, OpenBracket, m, Geq, Sp, D(3), Land, Open, z,
                        Eq, Open, D(0), Comma, D(1), Close, Lor, Sp, z, Eq, Open, D(0), Comma, Minus, D(1),
                        Close, Close, CloseBracket)),
                "A bracket around a condition is 1 if the condition holds and 0 otherwise. For m = 1 "
                    + "the second term is absent."),
            Theorem("extremal-weight-attains", "extremalWeight_attains",
                "The weight attains the bound",
                Rows(
                    Seq(Forall, Open, r, Comma, m, Colon, Naturals, Close, OpenBracket, Fn("NeZero", m),
                        CloseBracket, Comma, SemiSpace, m, Say("is", "odd"), Sp, Rightarrow),
                    Indent(Open, Forall, Sp, i, Sp, InMacro, Sp, Fn("Fin", r), Comma, SemiSpace, Sub(w, Seq(r,
                        Comma, m)), Open, Sub(e, i), Comma, D(0), Close, Eq, D(3), Cdot, Sp, Sup(D(2), i),
                        Close, Land, Open, m, Geq, Sp, D(3), Rightarrow, Sp, Sub(w, Seq(r, Comma, m)), Open,
                        D(0), Comma, D(1), Close, Eq, D(1), Land, Sp, Sub(w, Seq(r, Comma, m)), Open, D(0),
                        Comma, Minus, D(1), Close, Eq, D(1), Close),
                    Indent(Land, Open, Forall, Sp, z, Sp, InMacro, Sp, Sup(Sub(Field, D(2)), r), Times, Sp,
                        Integers, Slash, m, Comma, SemiSpace, Open, Forall, Sp, i, Sp, InMacro, Sp, Fn("Fin",
                        r), Comma, SemiSpace, z, Neq, Open, Sub(e, i), Comma, D(0), Close, Close, Land, Open, m,
                        Geq, Sp, D(3), Rightarrow, Sp, z, Neq, Open, D(0), Comma, D(1), Close, Land, Sp, z, Neq,
                        Open, D(0), Comma, Minus, D(1), Close, Close, Rightarrow, Sp, Sub(w, Seq(r, Comma, m)),
                        Open, z, Close, Eq, D(0), Close),
                    Indent(Land, Open, Forall, Sp, x, Sp, InMacro, Sp, Sup(Sub(Field, D(2)), r), Times, Sp,
                        Integers, Slash, m, Comma, SemiSpace, D(2), Cdot, Sp, Sub(v, x), Open, Sub(T, Sub(w,
                        Seq(r, Comma, m))), Close, Eq, Sup(D(2), r), Cdot, Open, m, Plus, D(1), Close, Close)), AssessedProvenance.FromRepo(),
                "The first three parts say what the weight is, without the brackets of the definition. "
                    + "The eigenvalues are the numbers s + 2 cos(2 pi j/m), where s is a sum of 3, 6, 12, "
                    + "..., 3 2^(r-1) with arbitrary signs. Two different sums s differ by at least 6, and "
                    + "the cosine term varies by at most 4, so different sums give disjoint lists. Each list "
                    + "has (m+1)/2 members. For m = 1 the cosine term is missing and there are 2^r "
                    + "eigenvalues.",
                "The number m has to be odd. For r = 0 and m = 2 the formula would give 2 v = 3. The "
                    + "condition NeZero(m) only records that m is not zero, so that Z/m is finite, and it "
                    + "follows from oddness."),
            Theorem("exact-range-for-translations", "exists_visibleDim_eq_iff",
                "The exact range for translation-invariant matrices",
                Rows(
                    Seq(Forall, Open, r, Comma, m, Colon, Naturals, Close, OpenBracket, Fn("NeZero", m),
                        CloseBracket, Open, v, Colon, Naturals, Close, Comma, SemiSpace, m, Say("is", "odd"),
                        Sp, Rightarrow),
                    Indent(Open, Open, Exists, Sp, K, Colon, Open, Sup(Sub(Field, D(2)), r), Times, Sp,
                        Integers, Slash, m, Close, Times, Open, Sup(Sub(Field, D(2)), r), Times, Sp, Integers,
                        Slash, m, Close, To, Sp, Reals, Comma, SemiSpace, Open, Forall, Sp, x, Comma, y, Comma,
                        SemiSpace, K, Open, x, Comma, y, Close, Eq, K, Open, y, Comma, x, Close, Close),
                    Indent(Indent(Land, Open, Forall, Sp, g, Comma, x, Comma, y, Comma, SemiSpace, K, Open, g,
                        Plus, x, Comma, g, Plus, y, Close, Eq, K, Open, x, Comma, y, Close, Close, Land, Open,
                        Forall, Sp, x, Comma, SemiSpace, Sub(v, x), Open, K, Close, Eq, v, Close, Close)),
                    Indent(Leftrightarrow, Sp, D(1), Leq, Sp, v, Sp, Land, Sp, D(2), Cdot, Sp, v, Leq, Sp,
                        Sup(D(2), r), Cdot, Open, m, Plus, D(1), Close, Close)), AssessedProvenance.FromRepo(),
                "The variables g, x and y run over F_2^r x Z/m. The irreducible real summands for the "
                    + "translations are the 2^r lines of the characters with values 1 and -1 and one plane "
                    + "for each pair of conjugate characters, together 2^r (m+1)/2. Every number from one to "
                    + "this one occurs, because the eigenvalues on the summands can be prescribed.",
                "For even m the bound is wrong. With r = 0 and m = 2 the matrix that exchanges two "
                    + "points has the eigenvalues 1 and -1, so v = 2, while 2 v = 4 is larger than m + 1 = 3. "
                    + "This example was checked by hand and is not compiled in Lean.")),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Combinatorics/SpectralGraph/VisibleDimension/IrreducibleLength")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Combinatorics/SpectralGraph/VisibleDimension/SignCharacters")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Combinatorics/SpectralGraph/VisibleDimension/TranslationMatrices")),
        ]));

    private static DocumentBlock Definition(string id, string name, string title, Formula formula,
        params string[] prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(formula), AssessedProvenance.FromRepo(),
            Blocks([.. prose.Select(text => Paragraph(Text(text)))]), DescribeRole.Definition);

    private static DocumentBlock Theorem(string id, string name, string title, Formula formula,
        AssessedProvenance provenance, params string[] prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(formula), provenance,
            Blocks([.. prose.Select(text => Paragraph(Text(text)))]), DescribeRole.Theorem);

    private static Formula Rows(params Formula[] rows) =>
        Disp(new Formula.Aligned([.. rows.Select(row => Seq(Amp, row))]));

    private static Formula Reals => Seq(Mathbb, Grp(F.Id("R")));

    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Integers => Seq(Mathbb, Grp(F.Id("Z")));

    private static Formula Field => Seq(Mathbb, Grp(F.Id("F")));

    private static Formula Fn(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula Sub(Formula value, Formula index) => Seq(value, Underscore, Grp(index));

    private static Formula Sup(Formula value, Formula exponent) => Seq(value, Caret, Grp(exponent));

    private static Formula Say(params string[] words) =>
        Seq(F.Text, Grp([.. words.SelectMany(word => new[] { Sp, F.Id(word) }), Sp]));

    private static Formula Indent(params Formula[] parts) => Seq(Quad, Sp, Seq(parts));
}
