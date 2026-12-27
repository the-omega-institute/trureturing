using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LatticeGauge.KleinGrid;

internal sealed class ChiralIndexDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/LatticeGauge/KleinGrid/ChiralIndex.";

    private static readonly Formula
        c = F.Id("c"), e = F.Id("e"), f = F.Id("f"), j = F.Id("j"), m = F.Id("m"), n = F.Id("n"),
        p = F.Id("p"), s = F.Id("s"), u = F.Id("u"), v = F.Id("v"), w = F.Id("w"), x = F.Id("x"),
        z = F.Id("z"), E = F.Id("E"), K = F.Id("K"), N = F.Id("N"), P = F.Id("P"), T = F.Id("T"),
        V = F.Id("V");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An operator that anticommutes with a parity maps the vectors of even parity to those of odd "
          + "parity, and the index of this map does not depend on the operator. For a normal operator the "
          + "index is the difference of the numbers of zero modes of the two parities. On a bipartite "
          + "graph it is the difference of the sizes of the two colour classes, and on the torus and "
          + "Klein-bottle grids with two even sides it is zero.",
        H("The index of an operator that exchanges two parities"),
        Blocks(
            Paragraph(Text("Let P be an operator on a finite-dimensional space V, with the eigenspaces V(+) and V(−) "
                + "for the eigenvalues 1 and −1. If an operator D satisfies DP = −PD, it maps V(+) to V(−) "
                + "and V(−) to V(+). The typical example is a bipartite graph. There P is multiplication by "
                + "1 on the black vertices and by −1 on the white vertices, and D is the operator that hops "
                + "along the edges.")),
            Paragraph(Text("The first two theorems belong to linear algebra and are standard. They show "
                + "which zero modes are forced by counting, and they are applied below to graphs and to "
                + "the grids on the torus and the Klein bottle.")),
            Definition("map-between-the-parities", "plusToMinus", "The map between the two parities",
                Rows(
                    Seq(Forall, Sp, K, Sp, F.Text, Grp(Sp, F.Id("field")), Comma, SemiSpace, Forall, Sp, V, Sp,
                        F.Text, Grp(Sp, F.Id("vector"), Sp, F.Id("space"), Sp, F.Id("over"), Sp), Sp, K, Comma,
                        SemiSpace, Every(Fn("End", V), F.Id("D"), P), F.Id("D"), Sp, P, Sp, Eq, Sp, Minus, Sp,
                        P, Sp, F.Id("D"), Sp, Rightarrow),
                    Seq(Quad, Sp, Vp, Sp, Eq, Sp, Fn("Ker", Seq(P, Minus, D(1))), Comma, SemiSpace, Vm, Sp, Eq,
                        Sp, Fn("Ker", Seq(P, Plus, D(1))), Comma, SemiSpace, Dp(F.Id("D")), Sp, Colon, Sp, Vp,
                        Sp, To, Sp, Vm, Comma, SemiSpace, Dp(F.Id("D")), Sp, x, Sp, Eq, Sp, F.Id("D"), Sp, x)),
                Paragraph(Text("For x in V(+) one has P(Dx) = −D(Px) = −Dx, so D maps V(+) to V(−). The "
                    + "index of a linear map between finite-dimensional spaces is the dimension of its "
                    + "kernel minus the dimension of its cokernel. It is written index below."))),
            Theorem("index-formula", "index_odd_operator", "The index does not depend on the operator",
                Rows(
                    Seq(Forall, Sp, K, Sp, F.Text, Grp(Sp, F.Id("field")), Comma, SemiSpace, Forall, Sp, V, Sp,
                        F.Text, Grp(Sp, F.Id("finite"), Minus, F.Id("dimensional"), Sp, F.Id("over"), Sp), Sp,
                        K, Comma, SemiSpace, Every(Fn("End", V), F.Id("D"), P), F.Id("D"), Sp, P, Sp, Eq, Sp,
                        Minus, Sp, P, Sp, F.Id("D"), Sp, Rightarrow),
                    Seq(Quad, Sp, Ix(F.Id("D")), Sp, Eq, Sp, Op("dim"), Sp, Vp, Sp, Minus, Sp, Op("dim"),
                        Sp, Vm),
                    Seq(Quad, Sp, Land, SemiSpace, Open, Sp, D(2), Sp, Neq, Sp, D(0), Sp, F.Text, Grp(Sp,
                        F.Id("in"), Sp), Sp, K, Sp, Rightarrow, Sp, P, Caret, Grp(D(2)), Sp, Eq, Sp, D(1), Sp,
                        Rightarrow),
                    Seq(Quad, Quad, Sp, At(P, N), Sp, Subseteq, Sp, N, SemiSpace, Land, SemiSpace, Tr(P, N),
                        Sp, Eq, Sp, Ix(F.Id("D")), SemiSpace, F.Text, Grp(Sp, F.Id("for"), Sp), Sp, N, Sp,
                        Eq, Sp, F.Cup, Underscore, Grp(j, Sp, Geq, Sp, D(0)), Sp, Op("Ker"), Sp, F.Id("D"),
                        Caret, Grp(j)),
                    Seq(Quad, Quad, Sp, Land, SemiSpace, Open, Sp, Op("Ker"), Sp, F.Id("D"), Sp, Eq, Sp,
                        Op("Ker"), Sp, F.Id("D"), Caret, Grp(D(2)), Sp, Rightarrow, Sp, At(P, Seq(Op("Ker"),
                        Sp, F.Id("D"))), Sp, Subseteq, Sp, Op("Ker"), Sp, F.Id("D"), SemiSpace, Land,
                        SemiSpace, Tr(P, Seq(Op("Ker"), Sp, F.Id("D"))), Sp, Eq, Sp, Ix(F.Id("D")), Sp,
                        Close, Sp, Close)),
                AssessedProvenance.FromRepo(),
                Paragraph(Text("Here tr(P|N) is the trace of the restriction of P to N, and the index is "
                    + "read as an element of K in the last two lines. The first formula is the "
                    + "rank–nullity theorem for the map from V(+) to V(−), which Mathlib contains as "
                    + "LinearMap.index_eq_of_finiteDimensional. The proof given here concerns the trace "
                    + "formulas.")),
                Paragraph(Text("For the trace formula, split V into the generalised kernel N and the "
                    + "space on which D is invertible, which is Fitting's decomposition. Both parts are "
                    + "invariant under P. On the second part conjugation by D turns P into −P, so the "
                    + "trace of P is zero there, and the trace of P on N equals the trace on V.")),
                Paragraph(Text("The trace formulas need P² = 1 and 2 ≠ 0. For D = 0 and P = 2 on a complex "
                    + "line V(+) and V(−) are zero, so the index is 0, while the trace is 2. In "
                    + "characteristic 2 take D = 0 and P = 1 on a line. Then V(+) and V(−) are both the "
                    + "whole line, so the index is 0, while the trace is 1. The last line needs its "
                    + "condition on the kernel. Take the 2 × 2 matrix D with the rows (0,1) and (0,0) and "
                    + "P = diag(1,−1). The index is 0, and P has the trace 1 on the kernel of D."))),
            Theorem("index-of-a-normal-operator", "index_normal_operator", "Normal operators",
                Rows(
                    Seq(Forall, Sp, V, Sp, F.Text, Grp(Sp, F.Id("finite"), Minus, F.Id("dimensional"), Sp,
                        F.Id("complex"), Sp, F.Id("inner"), Sp, F.Id("product"), Sp, F.Id("space")), Comma,
                        SemiSpace, Every(Fn("End", V), F.Id("D"), P)),
                    Seq(Quad, Sp, F.Id("D"), Caret, Grp(Star), Sp, F.Id("D"), Sp, Eq, Sp, F.Id("D"), Sp,
                        F.Id("D"), Caret, Grp(Star), Sp, Rightarrow, Sp, P, Caret, Grp(D(2)), Sp, Eq, Sp, D(1),
                        Sp, Rightarrow, Sp, F.Id("D"), Sp, P, Sp, Eq, Sp, Minus, Sp, P, Sp, F.Id("D"), Sp,
                        Rightarrow),
                    Seq(Quad, Quad, Sp, At(P, Seq(Op("Ker"), Sp, F.Id("D"))), Sp, Subseteq, Sp, Op("Ker"), Sp,
                        F.Id("D"), SemiSpace, Land, SemiSpace, Tr(P, Seq(Op("Ker"), Sp, F.Id("D"))), Sp, Eq,
                        Sp, Ix(F.Id("D")))),
                AssessedProvenance.FromRepo(),
                Paragraph(Text("A normal operator, for instance a Hermitian one, has the same kernel as its square. "
                    + "So the index is the number of zero modes with parity 1 minus the number of zero "
                    + "modes with parity −1."))),
            Definition("vertex-degree", "edgeDegree", "The degree of a vertex",
                Rows(
                    Seq(Forall, Sp, V, Comma, E, Sp, F.Text, Grp(Sp, F.Id("finite"), Sp, F.Id("sets")), Comma,
                        SemiSpace, Forall, Sp, SigmaLower, Comma, Tau, Sp, Colon, Sp, E, Sp, To, Sp, V, Comma,
                        SemiSpace, Every(V, p), Op("deg"), Open, p, Close, Sp, Eq, Sp, Abs(Seq(OpenBrace, Sp,
                        e, Sp, InMacro, Sp, E, Sp, Mid, Sp, At(SigmaLower, e), Sp, Eq, Sp, p, Sp, CloseBrace)),
                        Sp, Plus, Sp, Abs(Seq(OpenBrace, Sp, e, Sp, InMacro, Sp, E, Sp, Mid, Sp, At(Tau, e),
                        Sp, Eq, Sp, p, Sp, CloseBrace)))),
                Paragraph(Text("The multigraph has the vertex set V and an edge from σ(e) to τ(e) for every element "
                    + "e of E. Parallel edges are allowed."))),
            Definition("graph-hopping-operator", "graphHop", "The hopping operator of a graph",
                Rows(
                    Seq(Forall, Sp, V, Comma, E, Sp, F.Text, Grp(Sp, F.Id("finite"), Sp, F.Id("sets")), Comma,
                        SemiSpace, Forall, Sp, SigmaLower, Comma, Tau, Sp, Colon, Sp, E, Sp, To, Sp, V, Comma,
                        SemiSpace, Forall, Sp, w, Comma, z, Sp, Colon, Sp, E, Sp, To, Sp, Complexes, Comma,
                        SemiSpace, Forall, Sp, f, Sp, Colon, Sp, V, Sp, To, Sp, Complexes, Comma, SemiSpace,
                        Every(V, p)),
                    Seq(Quad, Sp, Open, Sub(F.Id("H"), Seq(w, Comma, z)), Sp, f, Close, Open, p, Close, Sp, Eq,
                        Sp, Sum, Underscore, Grp(At(SigmaLower, e), Sp, Eq, Sp, p), Sp, At(w, e), Sp, At(f,
                        At(Tau, e)), Sp, Plus, Sp, Sum, Underscore, Grp(At(Tau, e), Sp, Eq, Sp, p), Sp, At(z,
                        e), Sp, At(f, At(SigmaLower, e)))),
                Paragraph(Text("The two weights w(e) and z(e) belong to the two directions of the edge e and are "
                    + "independent of each other."))),
            Definition("colour-parity", "colourParity", "The colour parity",
                Rows(
                    Seq(Forall, Sp, V, Sp, F.Text, Grp(Sp, F.Id("set")), Comma, SemiSpace, Forall, Sp, c, Sp,
                        Colon, Sp, V, Sp, To, Sp, OpenBrace, D(0), Comma, D(1), CloseBrace, Comma, SemiSpace,
                        Forall, Sp, f, Sp, Colon, Sp, V, Sp, To, Sp, Complexes, Comma, SemiSpace, Every(V, p),
                        Open, Sub(P, c), Sp, f, Close, Open, p, Close, Sp, Eq, Sp, Begin, Grp(F.Id("cases")),
                        Sp, At(f, p), Comma, Sp, Amp, Sp, At(c, p), Sp, Eq, Sp, D(1), Sp, RowBreak, Sp, Minus,
                        At(f, p), Comma, Sp, Amp, Sp, At(c, p), Sp, Eq, Sp, D(0), Sp, End, Grp(F.Id("cases")))),
                Paragraph(Text("Vertices with c(p) = 1 are called black and vertices with c(p) = 0 white."))),
            Theorem("index-of-a-bipartite-graph", "graph_index", "Bipartite graphs",
                Rows(
                    Seq(Forall, Sp, V, Comma, E, Sp, F.Text, Grp(Sp, F.Id("finite"), Sp, F.Id("sets")), Comma,
                        SemiSpace, Forall, Sp, SigmaLower, Comma, Tau, Sp, Colon, Sp, E, Sp, To, Sp, V, Comma,
                        SemiSpace, Forall, Sp, c, Sp, Colon, Sp, V, Sp, To, Sp, OpenBrace, D(0), Comma, D(1),
                        CloseBrace, Comma, SemiSpace, Open, Sp, Every(E, e), At(c, At(SigmaLower, e)), Sp, Neq,
                        Sp, At(c, At(Tau, e)), Sp, Close, Sp, Rightarrow),
                    Seq(Quad, Sp, Forall, Sp, w, Comma, z, Sp, Colon, Sp, E, Sp, To, Sp, Complexes, Comma,
                        SemiSpace, Sub(F.Id("H"), Seq(w, Comma, z)), Sp, Sub(P, c), Sp, Eq, Sp, Minus, Sp,
                        Sub(P, c), Sp, Sub(F.Id("H"), Seq(w, Comma, z))),
                    Seq(Quad, Sp, Land, SemiSpace, Ix(Seq(Open, Sub(F.Id("H"), Seq(w, Comma, z)), Close)), Sp, Eq, Sp,
                        Abs(Seq(OpenBrace, Sp, p, Sp, InMacro, Sp, V, Sp, Mid, Sp, At(c, p), Sp, Eq, Sp, D(1),
                        Sp, CloseBrace)), Sp, Minus, Sp, Abs(Seq(OpenBrace, Sp, p, Sp, InMacro, Sp, V, Sp, Mid,
                        Sp, At(c, p), Sp, Eq, Sp, D(0), Sp, CloseBrace))),
                    Seq(Quad, Sp, Land, SemiSpace, D(4), Thin, Ix(Seq(Open, Sub(F.Id("H"), Seq(w, Comma, z)), Close)),
                        Sp, Eq, Sp, Sum, Underscore, Grp(At(c, p), Sp, Eq, Sp, D(1)), Sp, Open, D(4), Sp,
                        Minus, Sp, Op("deg"), Open, p, Close, Close, Sp, Minus, Sp, Sum, Underscore, Grp(At(c,
                        p), Sp, Eq, Sp, D(0)), Sp, Open, D(4), Sp, Minus, Sp, Op("deg"), Open, p, Close, Close)),
                AssessedProvenance.FromRepo(),
                Paragraph(Text("The condition on c says that every edge joins a black vertex to a white "
                    + "one. The map H(+) goes from the functions on the black vertices to the functions "
                    + "on the white ones. The second line counts vertices: at least | |B| − |W| | zero "
                    + "modes exist for any choice of weights if B and W are the colour classes.")),
                Paragraph(Text("The third line holds because the degrees of the black vertices and those of the "
                    + "white vertices have the same sum, the number of edges. On a surface cut into "
                    + "squares, 4 − deg(p) measures the curvature concentrated at p. So the index is a "
                    + "quarter of the difference of the total curvatures on the two colours, and the Euler "
                    + "characteristic is a quarter of their sum."))),
            Definition("klein-checkerboard-parity", "kleinParity", "The checkerboard parity on the Klein-bottle grid",
                Rows(
                    Seq(Every(Naturals, n, m), n, Sp, F.Text, Grp(Sp, F.Id("even")), Sp, Rightarrow, Sp, m, Sp,
                        F.Text, Grp(Sp, F.Id("even")), Sp, Rightarrow, Sp, Every(Kl(D(1), D(1)), f),
                        Every(Integers, u, v), Open, P, Sp, f, Close, Open, u, Comma, v, Close, Sp, Eq, Sp,
                        Open, Minus, D(1), Close, Caret, Grp(u, Plus, v), Sp, At(f, u, v))),
                Paragraph(Text("The space K(1,1) consists of the functions f with f(u+n,v) = f(u,v) and f(−u,v+m) = "
                    + "f(u,v), the functions on the Klein-bottle grid. The parity of u+v is well defined on "
                    + "the grid because n and m are even."))),
            Definition("torus-checkerboard-parity", "torusParity", "The checkerboard parity on the torus grid",
                Rows(
                    Seq(Every(Naturals, n, m), n, Sp, F.Text, Grp(Sp, F.Id("even")), Sp, Rightarrow, Sp, m, Sp,
                        F.Text, Grp(Sp, F.Id("even")), Sp, Rightarrow, Sp, Every(Tw(D(1), D(1)), f),
                        Every(Integers, u, v), Open, P, Sp, f, Close, Open, u, Comma, v, Close, Sp, Eq, Sp,
                        Open, Minus, D(1), Close, Caret, Grp(u, Plus, v), Sp, At(f, u, v))),
                Paragraph(Text("The space T(1,1) consists of the functions f with f(u+n,v) = f(u,v) and f(u,v+m) = "
                    + "f(u,v), the functions on the torus grid."))),
            Theorem("index-on-the-grids", "grid_index", "The index on the two grids is zero",
                Rows(
                    Seq(Every(Naturals, n, m), D(1), Sp, Leq, Sp, n, Sp, Rightarrow, Sp, D(1), Sp, Leq, Sp, m,
                        Sp, Rightarrow, Sp, n, Sp, F.Text, Grp(Sp, F.Id("even")), Sp, Rightarrow, Sp, m, Sp,
                        F.Text, Grp(Sp, F.Id("even")), Sp, Rightarrow),
                    Seq(Quad, Sp, Open, Sp, Every(Fn("KleinWeight", n, m), s), At(F.Id("D"), s), Sp, P, Sp, Eq,
                        Sp, Minus, Sp, P, Sp, At(F.Id("D"), s), SemiSpace, Land, SemiSpace, Ix(At(F.Id("D"),
                        s)), Sp, Eq, Sp, D(0), Sp, Close),
                    Seq(Quad, Sp, Land, SemiSpace, Open, Sp, Every(Fn("TorusWeight", n, m), s), At(F.Id("D"),
                        s), Sp, P, Sp, Eq, Sp, Minus, Sp, P, Sp, At(F.Id("D"), s), SemiSpace, Land, SemiSpace,
                        Ix(At(F.Id("D"), s)), Sp, Eq, Sp, D(0), Sp, Close)),
                AssessedProvenance.FromRepo(),
                Paragraph(Text("Here D(s) is the hopping operator of an arbitrary complex weight s on the edges of "
                    + "the grid, and P is the checkerboard parity. Both colours have nm/2 vertices.")),
                Paragraph(Text("For weights with flux π this explains why zero modes come in pairs of opposite "
                    + "parity, two on the Klein bottle and four on the torus. It also shows that no "
                    + "counting argument protects them."))))));

    private static DocumentBlock Definition(string id, string name, string title, Formula formula,
        params DocumentBlock[] body) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(formula), AssessedProvenance.FromRepo(), Blocks(body),
            DescribeRole.Definition);

    private static DocumentBlock Theorem(string id, string name, string title, Formula formula,
        AssessedProvenance provenance, params DocumentBlock[] body) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(formula), provenance, Blocks(body), DescribeRole.Theorem);

    private static Formula Rows(params Formula[] rows) =>
        Disp(new Formula.Aligned([.. rows.Select(row => Seq(Amp, row))]));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Fn(string name, params Formula[] arguments) =>
        new Formula.Apply(Op(name), [.. arguments]);

    private static Formula At(Formula function, params Formula[] arguments) =>
        new Formula.Apply(function, [.. arguments]);

    private static Formula Sub(Formula value, Formula index) => Seq(value, Underscore, Grp(index));

    private static Formula List(params Formula[] items) =>
        items.Aggregate((left, right) => Seq(left, Comma, Sp, right));

    private static Formula Every(Formula domain, params Formula[] variables) =>
        Seq(Forall, Sp, List(variables), Sp, InMacro, Sp, domain, Comma, SemiSpace);

    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Integers => Seq(Mathbb, Grp(F.Id("Z")));

    private static Formula Complexes => Seq(Mathbb, Grp(F.Id("C")));

    private static Formula Kl(Formula first, Formula second) =>
        Seq(Mathcal, Grp(K), Underscore, Grp(n, Comma, m), Open, first, Comma, second, Close);

    private static Formula Tw(Formula first, Formula second) =>
        Seq(Mathcal, Grp(T), Underscore, Grp(n, Comma, m), Open, first, Comma, second, Close);

    private static Formula Abs(Formula first) => Seq(Lvert, Sp, first, Sp, Rvert);

    private static Formula Tr(Formula first, Formula second) => Fn("tr", Seq(first, Sp, Bar, Sp, second));

    private static Formula Vp => Sub(V, Plus);

    private static Formula Vm => Sub(V, Minus);

    private static Formula Dp(Formula first) => Sub(first, Plus);

    private static Formula Ix(Formula first) => Fn("index", Dp(first));
}
