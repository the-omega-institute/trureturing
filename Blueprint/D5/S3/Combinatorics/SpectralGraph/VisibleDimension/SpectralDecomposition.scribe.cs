using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.VisibleDimension;

internal sealed class SpectralDecompositionDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Combinatorics/SpectralGraph/VisibleDimension/SpectralDecomposition.";

    private static readonly Formula
        E = F.Id("E"), f = F.Id("f"), G = F.Id("G"), g = F.Id("g"), j = F.Id("j"), K = F.Id("K"),
        P = F.Id("P"), v = F.Id("v"), X = F.Id("X"), x = F.Id("x"), y = F.Id("y");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The visible dimension of a vertex counts the eigenspaces in which its coordinate vector has a "
        + "nonzero component, and under a transitive symmetry group it is the number of distinct eigenvalues.",
        H("Visible Dimension and Eigenspaces"),
        Blocks(
            Paragraph(Text("Let X be a finite set and let K be a real matrix whose rows and columns are indexed by X. "
                + "The elements of X are called vertices, and K(x,y) is read as the strength of the "
                + "connection between x and y. A probe at the vertex x starts from the coordinate vector "
                + "delta_x, which is 1 at x and 0 elsewhere, and applies K again and again. The visible "
                + "dimension v_x(K) is the dimension of the space spanned by delta_x, K delta_x, K^2 delta_x "
                + "and so on. It measures how much of the space R^X can be reached from the single vertex x.")),
            Paragraph(Text("The path with three vertices and unit weights shows that the answer depends on the vertex. "
                + "K sends the middle vector to the sum of the two end vectors, and that sum back to twice "
                + "the middle vector, so the middle vertex sees two dimensions. Each end sees all three.")),
            Paragraph(Text("The space R^X carries its standard inner product. For a real number mu, E_mu(K) is the "
                + "space of vectors f with K f = mu f, and mult(K,mu) is its dimension, which is zero unless "
                + "mu is an eigenvalue. The orthogonal projection of a vector onto a subspace E is written "
                + "proj with index E, spec(K) is the set of real eigenvalues of K, and bars around a finite "
                + "set denote the number of its elements.")),
            Definition("automorphism-group", "autGroup",
                "Automorphisms of a matrix",
                Rows(
                    Seq(Forall, Open, X, Colon, Op("Type"), Close, Open, K, Colon, Sup(Reals, Seq(X, Times, Sp,
                        X)), Close, Comma),
                    Indent(Fn("Aut", K), Eq, OpenBrace, g, Sp, InMacro, Sp, Fn("Sym", X), Sp, Mid, Sp, Forall,
                        Sp, x, Comma, y, Sp, InMacro, Sp, X, Comma, SemiSpace, K, Open, g, Open, x, Close,
                        Comma, g, Open, y, Close, Close, Eq, K, Open, x, Comma, y, Close, CloseBrace)),
                "Sym(X) is the group of all permutations of X. For the adjacency matrix of a graph, "
                    + "Aut(K) is the automorphism group of the graph."),
            Definition("visible-dimension", "visibleDim",
                "The visible dimension",
                Rows(
                    Seq(Forall, Open, X, Colon, Op("Type"), Close, OpenBracket, Fn("Fintype", X), CloseBracket,
                        OpenBracket, Fn("DecidableEq", X), CloseBracket, Open, K, Colon, Sup(Reals, Seq(X,
                        Times, Sp, X)), Close, Open, x, Colon, X, Close, Comma),
                    Indent(Sub(v, x), Open, K, Close, Eq, Fn("dim", Seq(Op("span"), OpenBrace, Sup(K, j),
                        Sub(DeltaLower, x), Sp, Mid, Sp, j, Sp, InMacro, Sp, Naturals, CloseBrace)))),
                "This is the dimension of the Krylov space of the matrix K and the vector delta_x."),
            Definition("eigenspace", "eigSpace",
                "Eigenspaces",
                Rows(
                    Seq(Forall, Open, X, Colon, Op("Type"), Close, OpenBracket, Fn("Fintype", X), CloseBracket,
                        OpenBracket, Fn("DecidableEq", X), CloseBracket, Open, K, Colon, Sup(Reals, Seq(X,
                        Times, Sp, X)), Close, Open, Mu, Colon, Reals, Close, Comma, SemiSpace, Sub(E, Mu),
                        Open, K, Close, Eq, OpenBrace, f, Sp, InMacro, Sp, Sup(Reals, X), Sp, Mid, Sp, K, f, Eq,
                        Mu, Sp, f, CloseBrace)),
                "The subspace is zero when mu is not an eigenvalue."),
            Definition("multiplicity", "mult",
                "Multiplicity of an eigenvalue",
                Rows(
                    Seq(Forall, Open, X, Colon, Op("Type"), Close, OpenBracket, Fn("Fintype", X), CloseBracket,
                        OpenBracket, Fn("DecidableEq", X), CloseBracket, Open, K, Colon, Sup(Reals, Seq(X,
                        Times, Sp, X)), Close, Open, Mu, Colon, Reals, Close, Comma, SemiSpace, Fn("mult", K,
                        Mu), Eq, Fn("dim", Seq(Sub(E, Mu), Open, K, Close)))),
                "An eigenvalue is called simple if its multiplicity is one and double if its "
                    + "multiplicity is two."),
            Definition("permutation-operator", "permOp",
                "Permutation operators",
                Rows(
                    Seq(Forall, Open, X, Colon, Op("Type"), Close, OpenBracket, Fn("Fintype", X), CloseBracket,
                        OpenBracket, Fn("DecidableEq", X), CloseBracket, Open, SigmaLower, Colon, Fn("Sym", X),
                        Close, Open, f, Colon, Sup(Reals, X), Close, Open, x, Colon, X, Close, Comma, SemiSpace,
                        Open, Sub(P, SigmaLower), f, Close, Open, x, Close, Eq, f, Open, Sup(SigmaLower,
                        Seq(Minus, D(1))), Open, x, Close, Close)),
                "The operator moves the value of f at a vertex to the image of that vertex. It "
                    + "preserves the inner product and sends delta_x to delta at sigma(x)."),
            Theorem("visible-dimension-counts-eigenspaces", "visibleDim_eq_ncard",
                "The visible dimension counts eigenspaces",
                Rows(
                    Seq(Forall, Open, X, Colon, Op("Type"), Close, OpenBracket, Fn("Fintype", X), CloseBracket,
                        OpenBracket, Fn("DecidableEq", X), CloseBracket, Open, K, Colon, Sup(Reals, Seq(X,
                        Times, Sp, X)), Close, Comma),
                    Indent(Open, Forall, Sp, x, Comma, y, Sp, InMacro, Sp, X, Comma, SemiSpace, K, Open, x,
                        Comma, y, Close, Eq, K, Open, y, Comma, x, Close, Close, Rightarrow),
                    Indent(Forall, Sp, x, Sp, InMacro, Sp, X, Comma, SemiSpace, Sub(v, x), Open, K, Close, Eq,
                        Lvert, OpenBrace, Mu, Sp, InMacro, Sp, Reals, Sp, Mid, Sp, Sub(Op("proj"), Seq(Sub(E,
                        Mu), Open, K, Close)), Open, Sub(DeltaLower, x), Close, Neq, Sp, D(0), CloseBrace,
                        Rvert)), AssessedProvenance.FromRepo(),
                "Split delta_x into its components in the eigenspaces of K. The nonzero components are "
                    + "linearly independent, and K multiplies the component for mu by mu. A Vandermonde "
                    + "determinant shows that the powers of K separate the components, so the span contains "
                    + "each of them. The dimension is therefore the number of nonzero components. This is "
                    + "standard linear algebra.",
                "The matrix has to be symmetric. If the only nonzero entry of a matrix on two vertices "
                    + "is K(1,2) = 1, then delta_2 and K delta_2 = delta_1 are independent, so the second "
                    + "vertex sees two dimensions, but 0 is the only eigenvalue. This example was checked by "
                    + "hand and is not compiled in Lean."),
            Theorem("equal-spectral-weight", "norm_sq_proj",
                "Every vertex carries the same spectral weight",
                Rows(
                    Seq(Forall, Open, X, Colon, Op("Type"), Close, OpenBracket, Fn("Fintype", X), CloseBracket,
                        OpenBracket, Fn("DecidableEq", X), CloseBracket, Open, G, Colon, Op("Type"), Close,
                        OpenBracket, Fn("Group", G), CloseBracket, OpenBracket, Fn("MulAction", G, X),
                        CloseBracket, Open, K, Colon, Sup(Reals, Seq(X, Times, Sp, X)), Close, Comma),
                    Indent(Open, G, Say("acts", "transitively", "on"), X, Close, Land, Open, Forall, Sp, g, Sp,
                        InMacro, Sp, G, Comma, SemiSpace, Forall, Sp, x, Comma, y, Sp, InMacro, Sp, X, Comma,
                        SemiSpace, K, Open, g, Cdot, Sp, x, Comma, g, Cdot, Sp, y, Close, Eq, K, Open, x, Comma,
                        y, Close, Close, Rightarrow),
                    Indent(Forall, Sp, Mu, Sp, InMacro, Sp, Reals, Comma, SemiSpace, Forall, Sp, x, Sp, InMacro,
                        Sp, X, Comma, SemiSpace, Vert, Sp, Sub(Op("proj"), Seq(Sub(E, Mu), Open, K, Close)),
                        Open, Sub(DeltaLower, x), Close, Sup(Vert, D(2)), Eq, Seq(Frac, Grp(Fn("mult", K, Mu)),
                        Grp(Lvert, Sp, X, Rvert)))), AssessedProvenance.FromRepo(),
                "Summed over all vertices, the left side is the trace of the projection, which equals "
                    + "mult(K,mu). The symmetries map the eigenspace to itself and carry any coordinate "
                    + "vector to any other one, so all vertices contribute the same amount. The matrix does "
                    + "not have to be symmetric.",
                "Transitivity is needed. On the path with three vertices the eigenvalue 0 has the "
                    + "eigenvector (1, 0, -1) and multiplicity one, but the component of the middle vertex is "
                    + "zero. This example was checked by hand and is not compiled in Lean."),
            Theorem("visible-dimension-counts-eigenvalues", "visibleDim_eq_card_spectrum",
                "Visible dimension under a transitive symmetry group",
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
                        Rightarrow),
                    Indent(Forall, Sp, x, Sp, InMacro, Sp, X, Comma, SemiSpace, Sub(v, x), Open, K, Close, Eq,
                        Lvert, Sp, Fn("spec", K), Rvert)), AssessedProvenance.FromRepo(),
                "By the previous theorem, every eigenspace has a nonzero component at every vertex, so "
                    + "nothing is invisible and the count of the first theorem runs over all eigenvalues.",
                "Both assumptions are needed. The cyclic shift of three vertices commutes with all "
                    + "rotations, and every vertex sees three dimensions, but its only real eigenvalue is 1. "
                    + "The path with three vertices is symmetric and has three eigenvalues, and its middle "
                    + "vertex sees two dimensions. These examples were checked by hand and are not compiled "
                    + "in Lean.")),
        []));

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
