using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.VisibleDimension;

internal sealed class SignCharactersDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Combinatorics/SpectralGraph/VisibleDimension/SignCharacters.";

    private static LibraryNoteRef SurveySource =>
        LibraryNoteRef.Create("D5/L/AdjacencyProduct/liuzhou2022cayleyeigenvalues");

    private static readonly Formula
        G = F.Id("G"), g = F.Id("g"), K = F.Id("K"), k = F.Id("k"), m = F.Id("m"), N = F.Id("N"),
        r = F.Id("r"), S = F.Id("S"), v = F.Id("v"), X = F.Id("X"), x = F.Id("x"), Y = F.Id("Y"),
        y = F.Id("y");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A transitive symmetry group on 2^r m points, with m odd, allows at most 2^r simple eigenvalues and "
        + "at most 2^(r-1) (m+1) visible dimensions, and the equality case is a statement about "
        + "multiplicities.",
        H("Sign Characters and Simple Eigenvalues"),
        Blocks(
            Paragraph(Text("Let K be a real symmetric matrix with rows and columns indexed by a finite set X, and let "
                + "a group G of symmetries act transitively on X. Every vertex then sees as many dimensions "
                + "as K has distinct eigenvalues. Many different eigenvalues require many simple ones, that "
                + "is, eigenvalues with a one-dimensional eigenspace.")),
            Paragraph(Text("A simple eigenvalue forces a sign rule on the group. Each symmetry maps the eigenspace, a "
                + "line, to itself, so it multiplies the eigenvector by 1 or -1. This gives a homomorphism "
                + "from G to {1,-1}. The eigenvector is nowhere zero because the group is transitive, so a "
                + "symmetry that fixes a point has sign 1. The number of homomorphisms with this property "
                + "bounds the number of simple eigenvalues.")),
            Paragraph(Text("For an odd number of points there is only the trivial homomorphism. A transitive symmetry "
                + "group on m points, with m odd, therefore leaves one simple eigenvalue at most, and no "
                + "vertex sees more than (m+1)/2 dimensions. The rotations of a polygon with m corners show "
                + "that this value occurs.")),
            Definition("simple-eigenvalues", "simpleEigenvalues",
                "Simple eigenvalues",
                Rows(
                    Seq(Forall, Open, X, Colon, Op("Type"), Close, OpenBracket, Fn("Fintype", X), CloseBracket,
                        OpenBracket, Fn("DecidableEq", X), CloseBracket, Open, K, Colon, Sup(Reals, Seq(X,
                        Times, Sp, X)), Close, Comma, SemiSpace, S, Open, K, Close, Eq, OpenBrace, Mu, Sp,
                        InMacro, Sp, Reals, Sp, Mid, Sp, Fn("mult", K, Mu), Eq, D(1), CloseBrace)),
                "The number mult(K,mu) is the dimension of the space of vectors f with K f = mu f."),
            Definition("sign-characters", "signChars",
                "Sign characters",
                Rows(
                    Seq(Forall, Open, G, Colon, Op("Type"), Close, OpenBracket, Fn("Group", G), CloseBracket,
                        Open, Y, Colon, Op("Type"), Close, OpenBracket, Fn("MulAction", G, Y), CloseBracket,
                        Comma),
                    Indent(Fn("Sgn", G, Y), Eq, OpenBrace, Varepsilon, Sp, InMacro, Sp, Fn("Hom", G,
                        Seq(OpenBrace, D(1)), Seq(Minus, D(1), CloseBrace)), Sp, Mid, Sp, Forall, Sp, y, Sp,
                        InMacro, Sp, Y, Comma, SemiSpace, Forall, Sp, g, Sp, InMacro, Sp, G, Comma, SemiSpace,
                        g, Cdot, Sp, y, Eq, y, Sp, Rightarrow, Sp, Varepsilon, Open, g, Close, Eq, D(1),
                        CloseBrace)),
                "These are the homomorphisms to {1,-1} that are trivial on every point stabiliser. They "
                    + "form a group under multiplication."),
            Definition("sign-kernel", "signKernel",
                "The common kernel of the sign characters",
                Rows(
                    Seq(Forall, Open, G, Colon, Op("Type"), Close, OpenBracket, Fn("Group", G), CloseBracket,
                        Open, Y, Colon, Op("Type"), Close, OpenBracket, Fn("MulAction", G, Y), CloseBracket,
                        Comma, SemiSpace, N, Open, G, Comma, Y, Close, Eq, OpenBrace, g, Sp, InMacro, Sp, G, Sp,
                        Mid, Sp, Forall, Sp, Varepsilon, Sp, InMacro, Sp, Fn("Sgn", G, Y), Comma, SemiSpace,
                        Varepsilon, Open, g, Close, Eq, D(1), CloseBrace)),
                "The subgroup N(G,Y) is normal and contains every point stabiliser."),
            Theorem("number-of-sign-characters", "card_signChars",
                "The number of sign characters",
                Rows(
                    Seq(Forall, Open, G, Colon, Op("Type"), Close, OpenBracket, Fn("Group", G), CloseBracket,
                        Open, Y, Colon, Op("Type"), Close, OpenBracket, Fn("MulAction", G, Y), CloseBracket,
                        OpenBracket, Fn("FiniteIndex", Seq(N, Open, G, Comma, Y, Close)), CloseBracket, Comma),
                    Indent(Lvert, Sp, Fn("Sgn", G, Y), Rvert, Eq, OpenBracket, G, Colon, N, Open, G, Comma, Y,
                        Close, CloseBracket, Land, Open, Exists, Sp, k, Sp, InMacro, Sp, Naturals, Comma,
                        SemiSpace, Lvert, Sp, Fn("Sgn", G, Y), Rvert, Eq, Sup(D(2), k), Close),
                    Indent(Land, Open, Forall, Sp, y, Sp, InMacro, Sp, Y, Comma, SemiSpace, Lvert, Sp, Fn("Sgn",
                        G, Y), Rvert, Sp, Say("divides"), Lvert, Sp, G, Cdot, Sp, y, Rvert, Close, Comma, Quad,
                        Sp, G, Cdot, Sp, y, Eq, OpenBrace, g, Cdot, Sp, y, Sp, Mid, Sp, g, Sp, InMacro, Sp, G,
                        CloseBrace)), AssessedProvenance.FromRepo(),
                "The bracket [G : N(G,Y)] denotes the index of the subgroup, which is assumed to be finite, "
                    + "and G y is the orbit of y. The assumption holds as soon as some orbit is finite, in "
                    + "particular for every action on a finite nonempty set. The stabiliser of a point of a "
                    + "finite orbit has finite index in G and is contained in N(G,Y).",
                "The action does not have to be transitive. For a transitive action on a finite set the "
                    + "last condition says that the number of sign characters divides the number of points. "
                    + "The size of an infinite orbit is read as 0, and this case of the last condition has no "
                    + "content.",
                "Every square lies in N(G,Y), so the quotient of G by N(G,Y) is a finite abelian group "
                    + "in which every element is its own inverse. Sgn(G,Y) is its character group, and both "
                    + "have the same order, a power of two. The stabiliser of y is contained in N(G,Y), and "
                    + "its index is the size of the orbit of y."),
            Theorem("bound-on-visible-dimension", "visibleDim_bound",
                "The bound on the visible dimension",
                Rows(
                    Seq(Forall, Open, X, Colon, Op("Type"), Close, OpenBracket, Fn("Fintype", X), CloseBracket,
                        OpenBracket, Fn("DecidableEq", X), CloseBracket, Open, G, Colon, Op("Type"), Close,
                        OpenBracket, Fn("Group", G), CloseBracket, OpenBracket, Fn("MulAction", G, X),
                        CloseBracket, Open, K, Colon, Sup(Reals, Seq(X, Times, Sp, X)), Close, Open, r, Comma,
                        m, Colon, Naturals, Close, Comma),
                    Indent(Open, G, Say("acts", "transitively", "on"), X, Close, Land, Open, Forall, Sp, x,
                        Comma, y, Sp, InMacro, Sp, X, Comma, SemiSpace, K, Open, x, Comma, y, Close, Eq, K,
                        Open, y, Comma, x, Close, Close, Land, Open, Forall, Sp, g, Sp, InMacro, Sp, G, Comma,
                        SemiSpace, Forall, Sp, x, Comma, y, Sp, InMacro, Sp, X, Comma, SemiSpace, K, Open, g,
                        Cdot, Sp, x, Comma, g, Cdot, Sp, y, Close, Eq, K, Open, x, Comma, y, Close, Close),
                    Indent(Land, Sp, m, Say("is", "odd"), Sp, Land, Sp, Lvert, Sp, X, Rvert, Eq, Sup(D(2), r),
                        Cdot, Sp, m, Sp, Rightarrow, Sp, Forall, Sp, x, Sp, InMacro, Sp, X, Comma),
                    Indent(Exists, Sp, k, Sp, InMacro, Sp, Naturals, Comma, SemiSpace, k, Leq, Sp, r, Sp, Land,
                        Sp, Lvert, Sp, Fn("Sgn", G, X), Rvert, Eq, Sup(D(2), k), Sp, Land, Sp, Sup(D(2), k),
                        Say("divides"), Lvert, Sp, X, Rvert, Sp, Land, Sp, Lvert, Sp, S, Open, K, Close, Rvert,
                        Sp, Leq, Sp, Sup(D(2), k)),
                    Indent(Indent(Land, Sp, D(2), Cdot, Sp, Sub(v, x), Open, K, Close, Leq, Sp, Lvert, Sp, X,
                        Rvert, Plus, Sup(D(2), k), Sp, Land, Sp, D(2), Cdot, Sp, Sub(v, x), Open, K, Close, Leq,
                        Sp, Sup(D(2), r), Cdot, Open, m, Plus, D(1), Close))), AssessedProvenance.FromRepo(SurveySource),
                "Different simple eigenvalues give different sign characters, so K has at most 2^k "
                    + "simple eigenvalues. Every other eigenvalue has multiplicity at least two. The "
                    + "multiplicities add up to the number of points, so the number of eigenvalues is at most "
                    + "(|X| + 2^k)/2. For a transitive group this number is the visible dimension of every "
                    + "vertex.",
                "For the adjacency matrix of a vertex-transitive graph, with loops and parallel edges "
                    + "allowed, the bound 2^r on the number of simple eigenvalues is due to Sachs and "
                    + "Stiebitz (1982). The survey of Liu and Zhou on eigenvalues of Cayley graphs states it "
                    + "as Theorem 8, and the original paper was not consulted here.",
                "Transitivity and symmetry of K are needed. On three points the bound is two "
                    + "dimensions. The end of a path with three vertices sees three dimensions, and so does "
                    + "every vertex for the cyclic shift of three points, which is invariant under rotations "
                    + "but not symmetric. These examples were checked by hand and are not compiled in Lean."),
            Theorem("equality-in-the-bound", "visibleDim_eq_max_iff",
                "Equality in the bound",
                Rows(
                    Seq(Forall, Open, X, Colon, Op("Type"), Close, OpenBracket, Fn("Fintype", X), CloseBracket,
                        OpenBracket, Fn("DecidableEq", X), CloseBracket, Open, G, Colon, Op("Type"), Close,
                        OpenBracket, Fn("Group", G), CloseBracket, OpenBracket, Fn("MulAction", G, X),
                        CloseBracket, Open, K, Colon, Sup(Reals, Seq(X, Times, Sp, X)), Close, Open, r, Comma,
                        m, Colon, Naturals, Close, Comma),
                    Indent(Open, G, Say("acts", "transitively", "on"), X, Close, Land, Open, Forall, Sp, x,
                        Comma, y, Sp, InMacro, Sp, X, Comma, SemiSpace, K, Open, x, Comma, y, Close, Eq, K,
                        Open, y, Comma, x, Close, Close, Land, Open, Forall, Sp, g, Sp, InMacro, Sp, G, Comma,
                        SemiSpace, Forall, Sp, x, Comma, y, Sp, InMacro, Sp, X, Comma, SemiSpace, K, Open, g,
                        Cdot, Sp, x, Comma, g, Cdot, Sp, y, Close, Eq, K, Open, x, Comma, y, Close, Close),
                    Indent(Land, Sp, m, Say("is", "odd"), Sp, Land, Sp, Lvert, Sp, X, Rvert, Eq, Sup(D(2), r),
                        Cdot, Sp, m, Sp, Rightarrow, Sp, Forall, Sp, x, Sp, InMacro, Sp, X, Comma),
                    Indent(D(2), Cdot, Sp, Sub(v, x), Open, K, Close, Eq, Sup(D(2), r), Cdot, Open, m, Plus,
                        D(1), Close, Leftrightarrow, Sp, Lvert, Sp, S, Open, K, Close, Rvert, Eq, Sup(D(2), r),
                        Sp, Land, Open, Forall, Sp, Mu, Sp, InMacro, Sp, Fn("spec", K), Comma, SemiSpace,
                        Fn("mult", K, Mu), Sp, InMacro, OpenBrace, D(1), Comma, D(2), CloseBrace, Close)), AssessedProvenance.FromRepo(),
                "The set spec(K) contains the eigenvalues of K. The largest visible dimension is "
                    + "reached exactly when there are as many simple eigenvalues as the bound allows and no "
                    + "eigenvalue has multiplicity three or more.",
                "For m = 1 the condition says that all eigenvalues are simple, and then every vertex "
                    + "sees all 2^r dimensions.")),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Combinatorics/SpectralGraph/VisibleDimension/SpectralDecomposition")),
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

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Fn(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula Sub(Formula value, Formula index) => Seq(value, Underscore, Grp(index));

    private static Formula Sup(Formula value, Formula exponent) => Seq(value, Caret, Grp(exponent));

    private static Formula Say(params string[] words) =>
        Seq(F.Text, Grp([.. words.SelectMany(word => new[] { Sp, F.Id(word) }), Sp]));

    private static Formula Indent(params Formula[] parts) => Seq(Quad, Sp, Seq(parts));
}
