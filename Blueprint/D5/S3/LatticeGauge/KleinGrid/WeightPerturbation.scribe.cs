using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LatticeGauge.KleinGrid;

internal sealed class WeightPerturbationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/LatticeGauge/KleinGrid/WeightPerturbation.";

    private static readonly Formula
        a = F.Id("a"), b = F.Id("b"), d = F.Id("d"), m = F.Id("m"), n = F.Id("n"), p = F.Id("p"),
        s = F.Id("s"), u = F.Id("u"), v = F.Id("v"), x = F.Id("x"), y = F.Id("y");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "On a Klein-bottle grid the hopping operator of a generic real weight is invertible, and a "
          + "dimerisation of strength d turns the zero modes of a flux-pi weight into a gap of exactly "
          + "twice the smaller of the numbers |d| and 1.",
        H("Zero modes under a change of the weights"),
        Blocks(
            Paragraph(Text("The Klein-bottle grid has the integer points (u,v) as vertices, where (u,v) is "
                + "identified with (u+n,v) and with (−u,v+m). It has n·m vertices and 2·n·m edges. A weight "
                + "s gives a complex number a(u,v) to the edge from (u,v) to (u+1,v) and a complex number "
                + "b(u,v) to the edge from (u,v) to (u,v+1), compatible with the identifications, and the "
                + "complex conjugate to the reversed edge. The hopping operator D(s) replaces the value of "
                + "a function at a vertex by the weighted sum of its values at the four neighbours.")),
            Paragraph(Text("The weight has flux π if all weights have modulus one and their product around every "
                + "unit square is −1. Its holonomies are the product h(s) of the weights along the row v = "
                + "0 from u = 0 to u = n, and the product κ(s) along the column u = 0 from v = 0 to v = m.")),
            Paragraph(Text("On a grid with even sides the checkerboard colours have equally many "
                + "vertices, so the zero modes of a weight with flux π are not forced by counting. The "
                + "first theorem says that they disappear for almost all real weights, and it holds for "
                + "every grid size. The second one gives a one-parameter family of weights for which the "
                + "size of the resulting gap is known exactly.")),
            Definition("real-weight", "IsRealWeight", "Real weights",
                Rows(
                    Seq(Every(Naturals, n, m), Every(Fn("KleinWeight", n, m), s), s, Sp, F.Text, Grp(Sp,
                        F.Id("real")), Sp, Leftrightarrow, Sp, Every(Integers, u, v), At(Sub(a, s), u, v), Sp,
                        InMacro, Sp, Reals, SemiSpace, Land, SemiSpace, At(Sub(b, s), u, v), Sp, InMacro, Sp,
                        Reals)),
                Paragraph(Text("KleinWeight(n,m) is the set of all complex weights on the edges of the grid. The "
                    + "values need not have modulus one."))),
            Definition("edge-coordinates", "edgeCoord", "Edge coordinates",
                Rows(
                    Seq(Every(Naturals, n, m), Every(Fn("KleinWeight", n, m), s), Forall, Sp, u, Sp, Lt, Sp, n,
                        Comma, SemiSpace, Forall, Sp, v, Sp, Lt, Sp, m, Comma),
                    Seq(Quad, Sp, At(Sub(x, Seq(Open, u, Comma, v, Close)), s), Sp, Eq, Sp, Op("Re"), Sp,
                        At(Sub(a, s), u, v), Comma, Sp, Quad, Sp, At(Sub(y, Seq(Open, u, Comma, v, Close)), s),
                        Sp, Eq, Sp, Op("Re"), Sp, At(Sub(b, s), u, v))),
                Paragraph(Text("These are 2nm real numbers, one for each edge of the grid."))),
            Theorem("generic-real-weights-are-invertible", "klein_generic_invertible", "Generic real weights have no zero modes",
                Rows(
                    Seq(Every(Naturals, n, m), D(1), Sp, Leq, Sp, n, Sp, Rightarrow, Sp, D(1), Sp, Leq, Sp, m,
                        Sp, Rightarrow),
                    Seq(Quad, Sp, Open, Sp, s, Sp, Mapsto, Sp, Open, At(x, s), Comma, At(y, s), Close, Sp,
                        Close, Sp, InMacro, Sp, Fn("Bij", Seq(OpenBrace, Sp, s, Sp, InMacro, Sp,
                        Fn("KleinWeight", n, m), Sp, Mid, Sp, s, Sp, F.Text, Grp(Sp, F.Id("real")), Sp,
                        CloseBrace), Seq(Reals, Caret, Grp(D(2), n, m)))),
                    Seq(Quad, Sp, Land, SemiSpace, Open, Sp, Exist(Seq(Reals, OpenBracket, Sp, Sub(x, Seq(Open,
                        u, Comma, v, Close)), Comma, Sp, Sub(y, Seq(Open, u, Comma, v, Close)), Sp, Mid, Sp,
                        D(0), Sp, Leq, Sp, u, Sp, Lt, Sp, n, Comma, SemiSpace, D(0), Sp, Leq, Sp, v, Sp, Lt,
                        Sp, m, Sp, CloseBracket), p), p, Sp, Neq, Sp, D(0)),
                    Seq(Quad, Quad, Sp, Land, SemiSpace, Every(Fn("KleinWeight", n, m), s), s, Sp, F.Text,
                        Grp(Sp, F.Id("real")), Sp, Rightarrow, Sp, Open, Sp, At(p, At(x, s), At(y, s)), Sp,
                        Neq, Sp, D(0), Sp, Leftrightarrow, Sp, At(F.Id("D"), s), Sp, F.Text, Grp(Sp,
                        F.Id("invertible")), Sp, Close, Sp, Close)),
                AssessedProvenance.FromRepo(),
                Paragraph(Text("The singular real weights are therefore the zero set of one nonzero polynomial in "
                    + "2nm real variables, so they form a closed set of measure zero.")),
                Paragraph(Text("The polynomial is the determinant of the operator, and it is not the zero "
                    + "polynomial because some real weight has an invertible operator. For even n one can "
                    + "take a real weight with flux π and the row holonomy −(−1) to the power n/2. For "
                    + "odd n one can take the weight 1 on all horizontal edges and 0 on all vertical "
                    + "edges. A function f in the kernel then satisfies f(u+2,v) = −f(u,v). Going n "
                    + "double steps gives f = −f, because n is odd and f(u+2n,v) = f(u,v)."))),
            Definition("dimerised-weight", "dimerise", "Dimerisation",
                Rows(
                    Seq(Every(Naturals, n, m), m, Sp, F.Text, Grp(Sp, F.Id("even")), Sp, Rightarrow, Sp,
                        Every(Fn("KleinWeight", n, m), s), Every(Reals, d), s, Caret, Grp(Open, d, Close), Sp,
                        InMacro, Sp, Fn("KleinWeight", n, m), Comma, SemiSpace, Every(Integers, u, v)),
                    Seq(Quad, Sp, At(Sub(a, Seq(s, Caret, Grp(Open, d, Close))), u, v), Sp, Eq, Sp, At(Sub(a,
                        s), u, v), SemiSpace, Land, SemiSpace, At(Sub(b, Seq(s, Caret, Grp(Open, d, Close))),
                        u, v), Sp, Eq, Sp, Open, D(1), Sp, Plus, Sp, d, Sp, Open, Minus, D(1), Close, Caret,
                        Grp(v), Close, Thin, At(Sub(b, s), u, v))),
                Paragraph(Text("The vertical edges between the rows v and v+1 become alternately stronger and "
                    + "weaker. The evenness of m makes this compatible with the gluing."))),
            Theorem("gap-of-dimerised-weights", "klein_dimerised_gap", "The gap after dimerisation",
                Rows(
                    Seq(Every(Naturals, n, m), D(1), Sp, Leq, Sp, n, Sp, Rightarrow, Sp, D(1), Sp, Leq, Sp, m,
                        Sp, Rightarrow, Sp, m, Sp, F.Text, Grp(Sp, F.Id("even")), Sp, Rightarrow, Sp,
                        Every(Fn("KleinFluxWeight", n, m), s), Op("Ker"), Sp, At(F.Id("D"), s), Sp, Neq, Sp,
                        D(0), Sp, Rightarrow),
                    Seq(Quad, Sp, Every(Reals, d), Gap(At(F.Id("D"), Seq(s, Caret, Grp(Open, d, Close)))), Sp,
                        Eq, Sp, D(2), Sp, Fn("min", Abs(d), D(1)))),
                AssessedProvenance.FromRepo(),
                Paragraph(Text("Eig denotes the set of eigenvalues. For small d the gap opens linearly, "
                    + "from |d| = 1 on it has the constant value 2, and it does not depend on the size of "
                    + "the grid. For a real weight s the dimerised weight is real too.")),
                Paragraph(Text("The square of the operator stays diagonal in the trigonometric modes. A "
                    + "mode with horizontal angle θ and vertical wave number φ now has the value 4cos²θ + "
                    + "4d² + 4(1 − d²)cos²φ. The last two terms are an average of 4d² and 4 with the "
                    + "weights 1 − cos²φ and cos²φ, so they are at least 4 min(d²,1). For |d| ≤ 1 "
                    + "equality holds for the original zero modes, where cosθ = cosφ = 0, and for |d| ≥ 1 "
                    + "it holds for the modes with cosθ = 0 and cos²φ = 1, which exist because the "
                    + "operator has zero modes and m is even."))))));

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

    private static Formula Exist(Formula domain, params Formula[] variables) =>
        Seq(Exists, Sp, List(variables), Sp, InMacro, Sp, domain, Comma, SemiSpace);

    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Integers => Seq(Mathbb, Grp(F.Id("Z")));

    private static Formula Reals => Seq(Mathbb, Grp(F.Id("R")));

    private static Formula Abs(Formula first) => Seq(Lvert, Sp, first, Sp, Rvert);

    private static Formula Gap(Formula first) =>
        Seq(Min, Sp, OpenBrace, Sp, Abs(Nu), Sp, Mid, Sp, Nu, Sp, InMacro, Sp, Fn("Eig", first), Sp,
            CloseBrace);
}
