using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LatticeGauge.KleinGrid;

internal sealed class HoppingOperatorDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/LatticeGauge/KleinGrid/HoppingOperator.";

    private static readonly Formula
        a = F.Id("a"), b = F.Id("b"), f = F.Id("f"), g = F.Id("g"), h = F.Id("h"), k = F.Id("k"),
        m = F.Id("m"), n = F.Id("n"), r = F.Id("r"), s = F.Id("s"), t = F.Id("t"), u = F.Id("u"),
        v = F.Id("v"), K = F.Id("K"), T = F.Id("T");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Hopping operators with complex edge weights on Klein-bottle grids and torus grids, on "
          + "functions with twisted periodicity; they are Hermitian if the twisting factors have modulus "
          + "one.",
        H("Hopping operators on Klein-bottle and torus grids"),
        Blocks(
            Paragraph(Text("Take the square grid whose vertices are the integer points (u,v) of the plane. The torus "
                + "grid identifies (u,v) with (u+n,v) and with (u,v+m). The Klein-bottle grid identifies "
                + "(u,v) with (u+n,v) and with (−u,v+m), so a walk of m steps upwards comes back with left "
                + "and right exchanged. A function on one of these finite grids is a function on the plane "
                + "grid with the corresponding symmetry. Edges are counted in the plane modulo the "
                + "identifications, so parallel edges count separately and no lower bound on n and m is "
                + "needed.")),
            Paragraph(Text("Every edge carries a complex number, its weight, and the hopping operator replaces the "
                + "value at a vertex by the weighted sum of the values at the four neighbours. In physics "
                + "this is a particle hopping on a square lattice, and the product of the weights around a "
                + "square is the magnetic flux through it. Flux π means that this product is −1, which is "
                + "half a flux quantum. The same operator describes staggered lattice fermions.")),
            Definition("klein-twisted-functions", "kleinSpace", "Twisted functions for the Klein bottle",
                Rows(
                    Seq(Every(Naturals, n, m), Every(Complexes, h, Kappa)),
                    Seq(Quad, Sp, Kl(h, Kappa), Sp, Eq, Sp, OpenBrace, Sp, f, Sp, Colon, Sp, Plane, Sp, Mid,
                        Sp, Every(Integers, u, v)),
                    Seq(Quad, Quad, Sp, At(f, Seq(u, Plus, n), v), Sp, Eq, Sp, h, Sp, At(f, u, v), SemiSpace,
                        Land, SemiSpace, At(f, Seq(Minus, u), Seq(v, Plus, m)), Sp, Eq, Sp, Kappa, Sp, At(f, u,
                        v), Sp, CloseBrace)),
                Paragraph(Text("For h = κ = 1 these are the functions on the vertices of the Klein-bottle grid. "
                    + "Other factors h and κ appear when the phases of a weight are moved from the edges to "
                    + "the gluing conditions."))),
            Definition("torus-twisted-functions", "torusSpace", "Twisted functions for the torus",
                Rows(
                    Seq(Every(Naturals, n, m), Every(Complexes, h, k)),
                    Seq(Quad, Sp, Tw(h, k), Sp, Eq, Sp, OpenBrace, Sp, f, Sp, Colon, Sp, Plane, Sp, Mid, Sp,
                        Every(Integers, u, v)),
                    Seq(Quad, Quad, Sp, At(f, Seq(u, Plus, n), v), Sp, Eq, Sp, h, Sp, At(f, u, v), SemiSpace,
                        Land, SemiSpace, At(f, u, Seq(v, Plus, m)), Sp, Eq, Sp, k, Sp, At(f, u, v), Sp,
                        CloseBrace)),
                Paragraph(Text("For h = k = 1 these are the functions on the vertices of the n × m torus grid."))),
            Definition("grid-hopping-operator", "hop", "The hopping operator on the plane grid",
                Rows(
                    Seq(Forall, Sp, a, Comma, b, Comma, f, Sp, Colon, Sp, Plane, Comma, SemiSpace,
                        Every(Integers, u, v)),
                    Seq(Quad, Sp, Open, Sub(F.Id("H"), Seq(a, Comma, b)), Sp, f, Close, Open, u, Comma, v,
                        Close, Sp, Eq, Sp, At(a, u, v), Sp, At(f, Seq(u, Plus, D(1)), v), Sp, Plus, Sp,
                        Conj(At(a, Seq(u, Minus, D(1)), v)), Sp, At(f, Seq(u, Minus, D(1)), v)),
                    Seq(Quad, Quad, Sp, Plus, Sp, At(b, u, v), Sp, At(f, u, Seq(v, Plus, D(1))), Sp, Plus, Sp,
                        Conj(At(b, u, Seq(v, Minus, D(1)))), Sp, At(f, u, Seq(v, Minus, D(1))))),
                Paragraph(Text("Here a(u,v) is the weight of the directed edge from (u,v) to (u+1,v), and b(u,v) is "
                    + "the weight of the directed edge from (u,v) to (u,v+1). A reversed edge has the "
                    + "complex conjugate weight."))),
            Definition("klein-grid-weight", "KleinWeight", "Weights on the Klein-bottle grid",
                Rows(
                    Seq(Every(Naturals, n, m), Fn("KleinWeight", n, m), Sp, Eq, Sp, OpenBrace, Sp, Open, a,
                        Comma, b, Close, Sp, Mid, Sp, a, Comma, b, Sp, Colon, Sp, Plane, Comma, SemiSpace,
                        Every(Integers, u, v)),
                    Seq(Quad, Sp, At(a, Seq(u, Plus, n), v), Sp, Eq, Sp, At(a, u, v), SemiSpace, Land,
                        SemiSpace, At(b, Seq(u, Plus, n), v), Sp, Eq, Sp, At(b, u, v)),
                    Seq(Quad, Sp, Land, SemiSpace, At(a, Seq(Minus, u, Minus, D(1)), Seq(v, Plus, m)), Sp, Eq,
                        Sp, Conj(At(a, u, v)), SemiSpace, Land, SemiSpace, At(b, Seq(Minus, u), Seq(v, Plus,
                        m)), Sp, Eq, Sp, At(b, u, v), Sp, CloseBrace)),
                Paragraph(Text("The gluing map (u,v) ↦ (−u,v+m) sends the edge from (u,v) to (u+1,v) to the edge "
                    + "from (−u,v+m) to (−u−1,v+m). This is the reverse of the edge that starts at "
                    + "(−u−1,v+m), which explains the conjugate in the third condition. For a weight s the "
                    + "two functions are written a(s) and b(s).")),
                Paragraph(Text("The symmetry of the weight implies that the hopping operator maps twisted functions "
                    + "to twisted functions with the same factors. The restriction of the hopping operator "
                    + "to the functions with the factors h and κ is the operator of s:")),
                new DocumentBlock.DisplayFormula(Rows(
                    Seq(Every(Naturals, n, m), Every(Fn("KleinWeight", n, m), s), Every(Complexes, h, Kappa),
                        Every(Kl(h, Kappa), f)),
                    Seq(Quad, Sp, Dop(Seq(h, Comma, Kappa), s), Sp, Colon, Sp, Kl(h, Kappa), Sp, To, Sp, Kl(h,
                        Kappa), Comma, Sp, Quad, Sp, Dop(Seq(h, Comma, Kappa), s), Sp, f, Sp, Eq, Sp,
                        Sub(F.Id("H"), Seq(Sub(a, s), Comma, Sub(b, s))), Sp, f))),
                Paragraph(Text("The operator on the functions on the grid itself is the case h = κ = 1:")),
                new DocumentBlock.DisplayFormula(Rows(
                    Seq(Every(Naturals, n, m), Every(Fn("KleinWeight", n, m), s), At(F.Id("D"), s), Sp, Eq, Sp,
                        Dop(Seq(D(1), Comma, D(1)), s))))),
            Definition("torus-grid-weight", "TorusWeight", "Weights on the torus grid",
                Rows(
                    Seq(Every(Naturals, n, m), Fn("TorusWeight", n, m), Sp, Eq, Sp, OpenBrace, Sp, Open, a,
                        Comma, b, Close, Sp, Mid, Sp, a, Comma, b, Sp, Colon, Sp, Plane, Comma, SemiSpace,
                        Every(Integers, u, v)),
                    Seq(Quad, Sp, At(a, Seq(u, Plus, n), v), Sp, Eq, Sp, At(a, u, Seq(v, Plus, m)), Sp, Eq, Sp,
                        At(a, u, v), SemiSpace, Land, SemiSpace, At(b, Seq(u, Plus, n), v), Sp, Eq, Sp, At(b,
                        u, Seq(v, Plus, m)), Sp, Eq, Sp, At(b, u, v), Sp, CloseBrace)),
                Paragraph(Text("On the torus both identifications are translations, and the weights are doubly "
                    + "periodic. The operators of a weight are defined as before:")),
                new DocumentBlock.DisplayFormula(Rows(
                    Seq(Every(Naturals, n, m), Every(Fn("TorusWeight", n, m), s), Every(Complexes, h, k),
                        Every(Tw(h, k), f)),
                    Seq(Quad, Sp, Dop(Seq(h, Comma, k), s), Sp, Colon, Sp, Tw(h, k), Sp, To, Sp, Tw(h, k),
                        Comma, Sp, Quad, Sp, Dop(Seq(h, Comma, k), s), Sp, f, Sp, Eq, Sp, Sub(F.Id("H"),
                        Seq(Sub(a, s), Comma, Sub(b, s))), Sp, f, Comma, Sp, Quad, Sp, At(F.Id("D"), s), Sp,
                        Eq, Sp, Dop(Seq(D(1), Comma, D(1)), s))))),
            Definition("pi-flux-condition", "IsPiFlux", "Flux pi",
                Rows(
                    Seq(Forall, Sp, a, Comma, b, Sp, Colon, Sp, Plane, Comma, SemiSpace, Fn("IsPiFlux", a, b),
                        Sp, Leftrightarrow, Sp, Every(Integers, u, v)),
                    Seq(Quad, Sp, Abs(At(a, u, v)), Sp, Eq, Sp, D(1), SemiSpace, Land, SemiSpace, Abs(At(b, u,
                        v)), Sp, Eq, Sp, D(1)),
                    Seq(Quad, Sp, Land, SemiSpace, At(a, u, v), Thin, At(b, Seq(u, Plus, D(1)), v), Thin,
                        Conj(At(a, u, Seq(v, Plus, D(1)))), Thin, Conj(At(b, u, v)), Sp, Eq, Sp, Minus, D(1))),
                Paragraph(Text("The four factors belong to the four sides of the unit square with lower left corner "
                    + "(u,v), traversed counterclockwise. The sets KleinFluxWeight(n,m) and "
                    + "TorusFluxWeight(n,m) consist of the weights on the two grids that satisfy this "
                    + "condition."))),
            Definition("row-holonomy", "rowHol", "Row holonomy",
                Rows(
                    Seq(Every(Naturals, n), Forall, Sp, a, Sp, Colon, Sp, Plane, Comma, SemiSpace,
                        Every(Integers, v), Fn("rowHol", n, a, v), Sp, Eq, Sp, Prod, Underscore, Grp(D(0), Sp,
                        Leq, Sp, u, Sp, Lt, Sp, n), Sp, At(a, u, v))),
                Paragraph(Text("This is the product of the weights along the closed walk from (0,v) to (n,v). For a "
                    + "weight s on a grid of width n put h(s) = rowHol(n,a(s),0), the product along the row "
                    + "v = 0."))),
            Definition("column-holonomy", "colHol", "Column holonomy",
                Rows(
                    Seq(Every(Naturals, m), Forall, Sp, b, Sp, Colon, Sp, Plane, Comma, SemiSpace, Fn("colHol",
                        m, b), Sp, Eq, Sp, Prod, Underscore, Grp(D(0), Sp, Leq, Sp, v, Sp, Lt, Sp, m), Sp,
                        At(b, D(0), v))),
                Paragraph(Text("The walk from (0,0) to (0,m) is closed on both grids. For a weight s on a grid of "
                    + "height m put κ(s) = colHol(m,b(s))."))),
            Definition("klein-reference-weight", "refWeight", "The reference weight",
                Rows(
                    Seq(Every(Naturals, n, m), n, m, Sp, F.Text, Grp(Sp, F.Id("even")), Sp, Rightarrow, Sp, r,
                        Sp, Eq, Sp, Fn("refWeight", n, m), Sp, InMacro, Sp, Fn("KleinFluxWeight", n, m), Comma,
                        SemiSpace, Every(Integers, u, v)),
                    Seq(Quad, Sp, At(Sub(a, r), u, v), Sp, Eq, Sp, Begin, Grp(F.Id("cases")), Sp, D(1), Comma,
                        Sp, Amp, Sp, n, Sp, F.Text, Grp(Sp, F.Id("even")), Sp, RowBreak, Sp, Open, Minus, D(1),
                        Close, Caret, Grp(v), Comma, Sp, Amp, Sp, n, Sp, F.Text, Grp(Sp, F.Id("odd")), Sp, End,
                        Grp(F.Id("cases")), Sp, Qquad, Sp, At(Sub(b, r), u, v), Sp, Eq, Sp, Begin,
                        Grp(F.Id("cases")), Sp, Open, Minus, D(1), Close, Caret, Grp(u), Comma, Sp, Amp, Sp, n,
                        Sp, F.Text, Grp(Sp, F.Id("even")), Sp, RowBreak, Sp, D(1), Comma, Sp, Amp, Sp, n, Sp,
                        F.Text, Grp(Sp, F.Id("odd")), Sp, End, Grp(F.Id("cases")))),
                Paragraph(Text("All weights are signs, and exactly one side of every unit square has the weight −1. "
                    + "For even n the minus signs sit on the vertical edges of the odd columns, for odd "
                    + "n on the horizontal edges of the odd rows."))),
            Definition("torus-reference-weight", "refTorusWeight", "The reference weight on the torus",
                Rows(
                    Seq(Every(Naturals, n, m), n, m, Sp, F.Text, Grp(Sp, F.Id("even")), Sp, Rightarrow, Sp, t,
                        Sp, Eq, Sp, Fn("refTorusWeight", n, m), Sp, InMacro, Sp, Fn("TorusFluxWeight", n, m),
                        Comma),
                    Seq(Quad, Sp, Every(Integers, u, v), At(Sub(a, t), u, v), Sp, Eq, Sp, At(Sub(a, r), u, v),
                        SemiSpace, Land, SemiSpace, At(Sub(b, t), u, v), Sp, Eq, Sp, At(Sub(b, r), u, v),
                        Comma, Sp, Quad, Sp, r, Sp, Eq, Sp, Fn("refWeight", n, m))),
                Paragraph(Text("The same signs are compatible with the identifications of the torus."))),
            Definition("grid-inner-product", "boxInner", "The inner product over the vertices",
                Rows(
                    Seq(Every(Naturals, n, m), Forall, Sp, f, Comma, g, Sp, Colon, Sp, Plane, Comma, SemiSpace,
                        Langle, Sp, f, Comma, g, Sp, Rangle, Underscore, Grp(n, Comma, m), Sp, Eq, Sp, Sum,
                        Underscore, Grp(D(0), Sp, Leq, Sp, u, Sp, Lt, Sp, n), Sp, Sum, Underscore, Grp(D(0),
                        Sp, Leq, Sp, v, Sp, Lt, Sp, m), Sp, Conj(At(f, u, v)), Thin, At(g, u, v))),
                Paragraph(Text("The points with 0 ≤ u < n and 0 ≤ v < m represent every vertex of either grid "
                    + "exactly once."))),
            Theorem("grid-hopping-operators-are-hermitian", "grid_hermitian", "Hermiticity",
                Rows(
                    Every(Naturals, n, m),
                    Seq(Quad, Sp, Open, Sp, Every(Fn("KleinWeight", n, m), s), Every(Complexes, h, Kappa),
                        Abs(h), Sp, Eq, Sp, D(1), Sp, Rightarrow, Sp, Abs(Kappa), Sp, Eq, Sp, D(1), Sp,
                        Rightarrow),
                    Seq(Quad, Quad, Sp, Every(Kl(h, Kappa), f, g), Langle, Sp, f, Comma, Sp, Dop(Seq(h, Comma,
                        Kappa), s), Sp, g, Sp, Rangle, Underscore, Grp(n, Comma, m), Sp, Eq, Sp, Langle, Sp,
                        Dop(Seq(h, Comma, Kappa), s), Sp, f, Comma, Sp, g, Sp, Rangle, Underscore, Grp(n,
                        Comma, m), Sp, Close),
                    Seq(Quad, Sp, Land, SemiSpace, Open, Sp, Every(Fn("TorusWeight", n, m), s),
                        Every(Complexes, h, k), Abs(h), Sp, Eq, Sp, D(1), Sp, Rightarrow, Sp, Abs(k), Sp, Eq,
                        Sp, D(1), Sp, Rightarrow),
                    Seq(Quad, Quad, Sp, Every(Tw(h, k), f, g), Langle, Sp, f, Comma, Sp, Dop(Seq(h, Comma, k),
                        s), Sp, g, Sp, Rangle, Underscore, Grp(n, Comma, m), Sp, Eq, Sp, Langle, Sp, Dop(Seq(h,
                        Comma, k), s), Sp, f, Comma, Sp, g, Sp, Rangle, Underscore, Grp(n, Comma, m), Sp,
                        Close)),
                AssessedProvenance.FromRepo(),
                Paragraph(Text("The weights are arbitrary complex numbers here. The flux condition is not needed.")),
                Paragraph(Text("The proof is a summation by parts. Shifting the summation variable moves a neighbour "
                    + "from one factor to the other, and the boundary terms cancel because the twisting "
                    + "factors have modulus one. On the Klein bottle the shift in the vertical direction "
                    + "also reflects the row, and the sum over a full row does not change under this "
                    + "reflection."))))));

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

    private static Formula Plane => Seq(Integers, Caret, Grp(D(2)), Sp, To, Sp, Complexes);

    private static Formula Conj(Formula first) => Seq(Overline, Grp(first));

    private static Formula Abs(Formula first) => Seq(Lvert, Sp, first, Sp, Rvert);

    private static Formula Dop(Formula first, Formula second) => At(Sub(F.Id("D"), first), second);
}
