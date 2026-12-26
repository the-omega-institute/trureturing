using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.VisibleDimension;

internal sealed class FullVisibilityDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Combinatorics/SpectralGraph/VisibleDimension/FullVisibility.";

    private static LibraryNoteRef SurveySource =>
        LibraryNoteRef.Create("D5/L/AdjacencyProduct/liuzhou2022cayleyeigenvalues");

    private static readonly Formula
        e = F.Id("e"), G = F.Id("G"), g = F.Id("g"), K = F.Id("K"), r = F.Id("r"), t = F.Id("t"),
        v = F.Id("v"), w = F.Id("w"), X = F.Id("X"), x = F.Id("x"), y = F.Id("y");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A vertex of a real symmetric matrix with a transitive symmetry group sees all dimensions exactly "
        + "when the matrix is w(x+y) on a vector space over the field with two elements and the Walsh "
        + "transform of w is injective; the symmetry group then acts by the translations.",
        H("Full Visibility"),
        Blocks(
            Paragraph(Text("Let K be a real symmetric matrix with rows and columns indexed by a finite set X. A vertex "
                + "x sees all dimensions if the vectors delta_x, K delta_x, K^2 delta_x and so on span R^X. "
                + "Symmetry works against this, because vectors obtained from delta_x are unchanged by every "
                + "symmetry that fixes x. This section describes all matrices for which a transitive symmetry "
                + "group and full visibility occur together.")),
            Paragraph(Text("The answer is rigid. The number of points is a power of two, the points can be labelled by "
                + "binary words, and the entry K(x,y) depends only on the bitwise sum of the two labels. The "
                + "function w that gives the entry has a Walsh transform, the sum of w(t) (-1)^(xi(t)) over "
                + "all words t, and this transform takes different values at different linear forms xi.")),
            Paragraph(Text("The smallest example with more than two points has the four words 00, 01, 10 and 11 and "
                + "the weights w(01) = 1 and w(10) = 2, with all other weights zero. This is a cycle of "
                + "length four whose sides have the weights 1, 2, 1, 2.")),
            Theorem("full-visibility-equivalences", "fullVisibility_tfae",
                "Three descriptions of full visibility",
                Rows(
                    Seq(Forall, Open, X, Colon, Op("Type"), Close, OpenBracket, Fn("Fintype", X), CloseBracket,
                        OpenBracket, Fn("DecidableEq", X), CloseBracket, Open, G, Colon, Op("Type"), Close,
                        OpenBracket, Fn("Group", G), CloseBracket, OpenBracket, Fn("MulAction", G, X),
                        CloseBracket, Open, K, Colon, Sup(Reals, Seq(X, Times, Sp, X)), Close, Comma),
                    Indent(Open, G, Say("acts", "transitively", "on"), X, Close, Land, Open, Forall, Sp, x,
                        Comma, y, Sp, InMacro, Sp, X, Comma, SemiSpace, K, Open, x, Comma, y, Close, Eq, K,
                        Open, y, Comma, x, Close, Close, Land, Open, Forall, Sp, g, Sp, InMacro, Sp, G, Comma,
                        SemiSpace, Forall, Sp, x, Comma, y, Sp, InMacro, Sp, X, Comma, SemiSpace, K, Open, g,
                        Cdot, Sp, x, Comma, g, Cdot, Sp, y, Close, Eq, K, Open, x, Comma, y, Close, Close,
                        Rightarrow, Sp, Forall, Sp, x, Sp, InMacro, Sp, X, Comma),
                    Indent(Open, Sub(v, x), Open, K, Close, Eq, Lvert, Sp, X, Rvert, Sp, Leftrightarrow, Open,
                        Forall, Sp, Mu, Sp, InMacro, Sp, Fn("spec", K), Comma, SemiSpace, Fn("mult", K, Mu), Eq,
                        D(1), Close, Close),
                    Indent(Land, Open, Sub(v, x), Open, K, Close, Eq, Lvert, Sp, X, Rvert, Sp, Leftrightarrow,
                        Open, Exists, Sp, r, Sp, InMacro, Sp, Naturals, Comma, SemiSpace, Exists, Sp, e, Colon,
                        X, To, Sp, Sup(Sub(Field, D(2)), r), Comma, SemiSpace, Exists, Sp, w, Colon,
                        Sup(Sub(Field, D(2)), r), To, Sp, Reals, Comma, SemiSpace, e, Say("is", "bijective"),
                        Sp, Land, Sp, Lvert, Sp, X, Rvert, Eq, Sup(D(2), r), Sp, Land, Open, Forall, Sp, x,
                        Comma, y, Sp, InMacro, Sp, X, Comma, SemiSpace, K, Open, x, Comma, y, Close, Eq, w,
                        Open, e, Open, x, Close, Plus, e, Open, y, Close, Close, Close),
                    Indent(Indent(Land, Sp, Seq(Widehat, Grp(w)), Say("is", "injective"), Close, Close))), AssessedProvenance.FromRepo(SurveySource),
                "Here spec(K) is the set of eigenvalues, mult(K,mu) is the dimension of the eigenspace "
                    + "of mu, and w with a hat is the Walsh transform on the linear forms of F_2^r.",
                "Each vertex sees as many dimensions as there are eigenvalues, so full visibility means "
                    + "that all eigenvalues are simple. Every symmetry then multiplies each eigenvector by 1 "
                    + "or -1. Hence all symmetries are their own inverses and commute, and a transitive group "
                    + "of this kind acts like the translations of a vector space over F_2.",
                "For graphs in which loops and parallel edges are allowed, Sachs and Stiebitz (1982) "
                    + "proved that a vertex-transitive graph with only simple eigenvalues has 2^r vertices "
                    + "and an automorphism group in which every element is its own inverse. With more than "
                    + "two vertices such a graph must have parallel edges, so for simple graphs this happens "
                    + "only on one or two vertices. The survey of Liu and Zhou on eigenvalues of Cayley graphs "
                    + "states this as Theorem 12. The original paper was not consulted here.",
                "Both assumptions on K are needed. The path with three vertices is symmetric and has "
                    + "three simple eigenvalues, but no transitive symmetry group. The cyclic shift of three "
                    + "points is invariant under rotations and lets every vertex see all three dimensions, "
                    + "but it is not symmetric. In both cases the number of points is not a power of two. "
                    + "These examples were checked by hand and are not compiled in Lean."),
            Theorem("full-visibility-group", "fullVisibility_group",
                "Full visibility determines the symmetry group",
                Rows(
                    Seq(Forall, Open, X, Colon, Op("Type"), Close, OpenBracket, Fn("Fintype", X), CloseBracket,
                        OpenBracket, Fn("DecidableEq", X), CloseBracket, Open, G, Colon, Op("Type"), Close,
                        OpenBracket, Fn("Group", G), CloseBracket, OpenBracket, Fn("MulAction", G, X),
                        CloseBracket, Open, K, Colon, Sup(Reals, Seq(X, Times, Sp, X)), Close, Open, Sub(x,
                        D(0)), Colon, X, Close, Comma),
                    Indent(Open, G, Say("acts", "transitively", "on"), X, Close, Land, Open, Forall, Sp, x,
                        Comma, y, Sp, InMacro, Sp, X, Comma, SemiSpace, K, Open, x, Comma, y, Close, Eq, K,
                        Open, y, Comma, x, Close, Close, Land, Open, Forall, Sp, g, Sp, InMacro, Sp, G, Comma,
                        SemiSpace, Forall, Sp, x, Comma, y, Sp, InMacro, Sp, X, Comma, SemiSpace, K, Open, g,
                        Cdot, Sp, x, Comma, g, Cdot, Sp, y, Close, Eq, K, Open, x, Comma, y, Close, Close, Land,
                        Sp, Sub(v, Sub(x, D(0))), Open, K, Close, Eq, Lvert, Sp, X, Rvert, Sp, Rightarrow),
                    Indent(Exists, Sp, r, Sp, InMacro, Sp, Naturals, Comma, SemiSpace, Exists, Sp, e, Colon, X,
                        To, Sp, Sup(Sub(Field, D(2)), r), Comma, SemiSpace, Exists, Sp, w, Colon, Sup(Sub(Field,
                        D(2)), r), To, Sp, Reals, Comma, SemiSpace, e, Say("is", "bijective"), Sp, Land, Sp,
                        Lvert, Sp, X, Rvert, Eq, Sup(D(2), r), Sp, Land, Open, Forall, Sp, x, Comma, y, Sp,
                        InMacro, Sp, X, Comma, SemiSpace, K, Open, x, Comma, y, Close, Eq, w, Open, e, Open, x,
                        Close, Plus, e, Open, y, Close, Close, Close),
                    Indent(Indent(Land, Sp, Seq(Widehat, Grp(w)), Say("is", "injective"))),
                    Indent(Indent(Land, Open, Forall, Sp, SigmaLower, Sp, InMacro, Sp, Fn("Sym", X), Comma,
                        SemiSpace, SigmaLower, Sp, InMacro, Sp, Fn("Aut", K), Sp, Leftrightarrow, Open, Exists,
                        Sp, t, Sp, InMacro, Sp, Sup(Sub(Field, D(2)), r), Comma, SemiSpace, Forall, Sp, x, Sp,
                        InMacro, Sp, X, Comma, SemiSpace, e, Open, SigmaLower, Open, x, Close, Close, Eq, t,
                        Plus, e, Open, x, Close, Close, Close)),
                    Indent(Indent(Land, Open, Forall, Sp, SigmaLower, Sp, InMacro, Sp, Fn("Aut", K), Comma,
                        SemiSpace, Exists, Sp, g, Sp, InMacro, Sp, G, Comma, SemiSpace, Forall, Sp, x, Sp,
                        InMacro, Sp, X, Comma, SemiSpace, g, Cdot, Sp, x, Eq, SigmaLower, Open, x, Close,
                        Close))), AssessedProvenance.FromRepo(),
                "Sym(X) is the group of permutations of X, Aut(K) consists of the permutations that "
                    + "preserve all entries of K, and w with a hat is the Walsh transform of w. The theorem says that Aut(K) has exactly 2^r elements, the "
                    + "translations of the labels, and that a transitive group G of symmetries realises all "
                    + "of them. No smaller group of symmetries is transitive, and no larger one preserves K.",
                "The group G itself can be larger than Aut(K) if some of its elements fix all points.",
                "The converse is false. Take the eight binary words of length three and give the "
                    + "weights 1, 2 and 3 to the three unit vectors and the weight 0 to all other words. The "
                    + "three weights are different, so an automorphism that fixes one word fixes its "
                    + "neighbours and hence all words, and Aut(K) consists of the eight translations. But 1 + "
                    + "2 - 3 = 0, the transform has only seven different values, and no vertex sees more than "
                    + "seven dimensions. This example was checked by hand and is not compiled in Lean.")),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Combinatorics/SpectralGraph/VisibleDimension/TranslationMatrices")),
        ]));

    private static DocumentBlock Theorem(string id, string name, string title, Formula formula,
        AssessedProvenance provenance, params string[] prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(formula), provenance,
            Blocks([.. prose.Select(text => Paragraph(Text(text)))]), DescribeRole.Theorem);

    private static Formula Rows(params Formula[] rows) =>
        Disp(new Formula.Aligned([.. rows.Select(row => Seq(Amp, row))]));

    private static Formula Reals => Seq(Mathbb, Grp(F.Id("R")));

    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Field => Seq(Mathbb, Grp(F.Id("F")));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Fn(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula Sub(Formula value, Formula index) => Seq(value, Underscore, Grp(index));

    private static Formula Sup(Formula value, Formula exponent) => Seq(value, Caret, Grp(exponent));

    private static Formula Say(params string[] words) =>
        Seq(F.Text, Grp([.. words.SelectMany(word => new[] { Sp, F.Id(word) }), Sp]));

    private static Formula Indent(params Formula[] parts) => Seq(Quad, Sp, Seq(parts));
}
