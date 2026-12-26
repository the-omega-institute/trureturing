using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LatticeGauge.KleinGrid;

internal sealed class QuadrangulationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/LatticeGauge/KleinGrid/Quadrangulation.";

    private static readonly Formula
        d = F.Id("d"), f = F.Id("f"), g = F.Id("g"), k = F.Id("k"), o = F.Id("o"), q = F.Id("q"),
        s = F.Id("s"), t = F.Id("t"), x = F.Id("x"), y = F.Id("y"), z = F.Id("z"), B = F.Id("B"),
        W = F.Id("W");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "On every closed connected surface the difference between the numbers of black and white "
          + "vertices of a bipartite quadrangulation can be any integer.",
        H("Colour differences of bipartite quadrangulations"),
        Blocks(
            Paragraph(Text("Cut a closed surface into finitely many squares that meet along edges, and suppose that "
                + "the vertices can be coloured black and white such that every edge joins the two colours. "
                + "For the usual grids on the torus and the Klein bottle both colours have the same number "
                + "of vertices. This raises the question whether the topology of the surface restricts the "
                + "difference. It does not.")),
            Paragraph(Text("Such a surface is described by its gluing. Every square has two black and two white "
                + "corners in alternating order, and its four sides are numbered by pairs of a black and a "
                + "white corner. The sides of all squares are glued in pairs, black end to black end. "
                + "Vertices, connectedness, orientability and the Euler characteristic can be read off from "
                + "the gluing. By the classification of closed surfaces, a connected closed surface is "
                + "determined by its orientability and its Euler characteristic.")),
            Definition("bipartite-quadrangulation", "BipartiteQuadrangulation", "Bipartite quadrangulations",
                Rows(
                    Seq(Forall, Sp, F.Id("F"), Sp, F.Text, Grp(Sp, F.Id("set")), Comma, SemiSpace,
                        Fn("BipartiteQuadrangulation", F.Id("F")), Sp, Eq, Sp, OpenBrace, Sp, q, Sp, Colon, Sp,
                        F.Id("F"), Sp, Times, Sp, OpenBrace, D(0), Comma, D(1), CloseBrace, Caret, Grp(D(2)),
                        Sp, To, Sp, F.Id("F"), Sp, Times, Sp, OpenBrace, D(0), Comma, D(1), CloseBrace, Caret,
                        Grp(D(2)), Sp, Mid),
                    Seq(Quad, Sp, Every(Seq(F.Id("F"), Sp, Times, Sp, OpenBrace, D(0), Comma, D(1), CloseBrace,
                        Caret, Grp(D(2))), s), At(q, At(q, s)), Sp, Eq, Sp, s, SemiSpace, Land, SemiSpace,
                        At(q, s), Sp, Neq, Sp, s, Sp, CloseBrace)),
                Paragraph(Text("The elements of F are the squares. The square f has the black corners (f,0) and "
                    + "(f,1), the white corners (f,0) and (f,1), and the cyclic order black 0, white 0, "
                    + "black 1, white 1. The side (f,x,y) joins the black corner x to the white corner y of "
                    + "the square f. The map q sends each side to the side that it is glued to.")),
                Paragraph(Text("Two corners of the same colour become the same vertex if they are ends of sides that "
                    + "are glued together. So the sets B(q) of black vertices and W(q) of white vertices "
                    + "are quotients of the sets of corners:")),
                new DocumentBlock.DisplayFormula(Rows(
                    Seq(Forall, Sp, F.Id("F"), Sp, F.Text, Grp(Sp, F.Id("set")), Comma, SemiSpace,
                        Every(Fn("BipartiteQuadrangulation", F.Id("F")), q)),
                    Seq(Quad, Sp, At(B, q), Sp, Eq, Sp, Open, Sp, F.Id("F"), Sp, Times, Sp, OpenBrace, D(0),
                        Comma, D(1), CloseBrace, Sp, Close, Sp, Slash, Sp, Sim, Comma, Sp, Quad, Sp, Open, f,
                        Comma, x, Close, Sp, Sim, Sp, Open, g, Comma, z, Close, Sp, F.Text, Grp(Sp,
                        F.Id("whenever"), Sp), Sp, At(q, f, x, y), Sp, Eq, Sp, Open, g, Comma, z, Comma, t,
                        Close, Sp, F.Text, Grp(Sp, F.Id("for"), Sp, F.Id("some"), Sp), Sp, y, Comma, t, Sp,
                        InMacro, Sp, OpenBrace, D(0), Comma, D(1), CloseBrace, Comma),
                    Seq(Quad, Sp, At(W, q), Sp, Eq, Sp, Open, Sp, F.Id("F"), Sp, Times, Sp, OpenBrace, D(0),
                        Comma, D(1), CloseBrace, Sp, Close, Sp, Slash, Sp, Sim, Comma, Sp, Quad, Sp, Open, f,
                        Comma, y, Close, Sp, Sim, Sp, Open, g, Comma, t, Close, Sp, F.Text, Grp(Sp,
                        F.Id("whenever"), Sp), Sp, At(q, f, x, y), Sp, Eq, Sp, Open, g, Comma, z, Comma, t,
                        Close, Sp, F.Text, Grp(Sp, F.Id("for"), Sp, F.Id("some"), Sp), Sp, x, Comma, z, Sp,
                        InMacro, Sp, OpenBrace, D(0), Comma, D(1), CloseBrace))),
                Paragraph(Text("In each line the symbol ∼ denotes the equivalence relation generated by the listed "
                    + "pairs. The Euler characteristic is the number of vertices minus the number of edges "
                    + "plus the number of squares. There are four sides at every square and two sides at "
                    + "every edge:")),
                new DocumentBlock.DisplayFormula(Rows(
                    Seq(Forall, Sp, F.Id("F"), Sp, F.Text, Grp(Sp, F.Id("finite"), Sp, F.Id("set")), Comma,
                        SemiSpace, Every(Fn("BipartiteQuadrangulation", F.Id("F")), q), Fn("euler", q), Sp, Eq,
                        Sp, Abs(At(B, q)), Sp, Plus, Sp, Abs(At(W, q)), Sp, Minus, Sp, D(4), Sp,
                        Abs(F.Id("F")), Sp, Slash, Sp, D(2), Sp, Plus, Sp, Abs(F.Id("F"))))),
                Paragraph(Text("The surface is connected if there is at least one square and any two squares are "
                    + "joined by a chain of squares in which neighbours share an edge:")),
                new DocumentBlock.DisplayFormula(Rows(
                    Seq(Forall, Sp, F.Id("F"), Sp, F.Text, Grp(Sp, F.Id("set")), Comma, SemiSpace,
                        Every(Fn("BipartiteQuadrangulation", F.Id("F")), q), q, Sp, F.Text, Grp(Sp,
                        F.Id("connected")), Sp, Leftrightarrow, Sp, F.Id("F"), Sp, Neq, Sp, Emptyset,
                        SemiSpace, Land, SemiSpace, Every(F.Id("F"), f, g), f, Sp, Equiv, Sp, g, Comma),
                    Seq(Quad, Sp, f, Sp, Equiv, Sp, g, Sp, F.Text, Grp(Sp, F.Id("whenever"), Sp), Sp, At(q, f,
                        x, y), Sp, Eq, Sp, Open, g, Comma, z, Comma, t, Close, Sp, F.Text, Grp(Sp, F.Id("for"),
                        Sp, F.Id("some"), Sp), Sp, x, Comma, y, Comma, z, Comma, t, Sp, InMacro, Sp, OpenBrace,
                        D(0), Comma, D(1), CloseBrace))),
                Paragraph(Text("Here ≡ is the equivalence relation generated by the listed pairs. The surface is "
                    + "orientable if one of the two orientations can be chosen for every square such that "
                    + "the two sides of every edge run in opposite directions. In the cyclic order given "
                    + "above the side (f,x,y) runs from black to white exactly if x = y, which gives the "
                    + "following condition:")),
                new DocumentBlock.DisplayFormula(Rows(
                    Seq(Forall, Sp, F.Id("F"), Sp, F.Text, Grp(Sp, F.Id("set")), Comma, SemiSpace,
                        Every(Fn("BipartiteQuadrangulation", F.Id("F")), q), q, Sp, F.Text, Grp(Sp,
                        F.Id("orientable")), Sp, Leftrightarrow, Sp, Exists, Sp, o, Sp, Colon, Sp, F.Id("F"),
                        Sp, To, Sp, OpenBrace, D(0), Comma, D(1), CloseBrace, Comma),
                    Seq(Quad, Sp, Every(F.Id("F"), f, g), Every(Seq(OpenBrace, D(0), Comma, D(1), CloseBrace),
                        x, y, z, t), At(q, f, x, y), Sp, Eq, Sp, Open, g, Comma, z, Comma, t, Close, Sp,
                        Rightarrow, Sp, At(o, f), Sp, Plus, Sp, x, Sp, Plus, Sp, y, Sp, Neq, Sp, At(o, g), Sp,
                        Plus, Sp, z, Sp, Plus, Sp, t, SemiSpace, Open, Op("mod"), Sp, D(2), Close)))),
            Theorem("colour-differences-on-surfaces", "exists_quadrangulation", "Every integer occurs on every closed surface",
                Rows(
                    Every(Integers, d),
                    Seq(Quad, Sp, Open, Sp, Every(Naturals, g), Exists, Sp, F.Id("F"), Sp, F.Text, Grp(Sp,
                        F.Id("finite"), Sp, F.Id("set")), Comma, SemiSpace,
                        Exist(Fn("BipartiteQuadrangulation", F.Id("F")), q), q, Sp, F.Text, Grp(Sp,
                        F.Id("connected")), SemiSpace, Land, SemiSpace, q, Sp, F.Text, Grp(Sp,
                        F.Id("orientable"))),
                    Seq(Quad, Quad, Sp, Land, SemiSpace, Fn("euler", q), Sp, Eq, Sp, D(2), Sp, Minus, Sp, D(2),
                        Sp, g, SemiSpace, Land, SemiSpace, Abs(At(B, q)), Sp, Minus, Sp, Abs(At(W, q)), Sp, Eq,
                        Sp, d, Sp, Close),
                    Seq(Quad, Sp, Land, SemiSpace, Open, Sp, Every(Naturals, k), D(1), Sp, Leq, Sp, k, Sp,
                        Rightarrow, Sp, Exists, Sp, F.Id("F"), Sp, F.Text, Grp(Sp, F.Id("finite"), Sp,
                        F.Id("set")), Comma, SemiSpace, Exist(Fn("BipartiteQuadrangulation", F.Id("F")), q), q,
                        Sp, F.Text, Grp(Sp, F.Id("connected"))),
                    Seq(Quad, Quad, Sp, Land, SemiSpace, Neg, Sp, Open, Sp, q, Sp, F.Text, Grp(Sp,
                        F.Id("orientable")), Sp, Close, SemiSpace, Land, SemiSpace, Fn("euler", q), Sp, Eq, Sp,
                        D(2), Sp, Minus, Sp, k, SemiSpace, Land, SemiSpace, Abs(At(B, q)), Sp, Minus, Sp,
                        Abs(At(W, q)), Sp, Eq, Sp, d, Sp, Close)),
                AssessedProvenance.FromRepo(),
                Paragraph(Text("The first part concerns the orientable surfaces of genus g and the second part the "
                    + "non-orientable surfaces with k crosscaps. For a hopping operator on the vertices, d "
                    + "is its index, that is, the number of zero modes on the black vertices minus the "
                    + "number on the white ones for Hermitian weights.")),
                Paragraph(Text("Quadrangulations of the sphere with an arbitrary difference are built from few "
                    + "squares. If one edge is cut open in each of two quadrangulations, the two slits can "
                    + "be glued crosswise. This gives the connected sum, in which the two ends of the cut "
                    + "edges are identified, black with black and white with white. The colour difference "
                    + "of the sum is the sum of the colour differences. Adding fixed quadrangulations of "
                    + "the torus and of the projective plane then reaches every closed surface."))))));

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

    private static Formula List(params Formula[] items) =>
        items.Aggregate((left, right) => Seq(left, Comma, Sp, right));

    private static Formula Every(Formula domain, params Formula[] variables) =>
        Seq(Forall, Sp, List(variables), Sp, InMacro, Sp, domain, Comma, SemiSpace);

    private static Formula Exist(Formula domain, params Formula[] variables) =>
        Seq(Exists, Sp, List(variables), Sp, InMacro, Sp, domain, Comma, SemiSpace);

    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Integers => Seq(Mathbb, Grp(F.Id("Z")));

    private static Formula Abs(Formula first) => Seq(Lvert, Sp, first, Sp, Rvert);
}
