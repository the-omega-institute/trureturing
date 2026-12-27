using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LatticeGauge.KleinGrid;

internal sealed class KleinZeroModesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/LatticeGauge/KleinGrid/KleinZeroModes.";

    private static LibraryNoteRef SeibergZhang => LibraryNoteRef.Create("D5/L/LatticeGauge/seibergzhang2026staggered");

    private static readonly Formula
        e = F.Id("e"), h = F.Id("h"), i = F.Id("i"), m = F.Id("m"), n = F.Id("n"), r = F.Id("r"),
        s = F.Id("s"), u = F.Id("u"), v = F.Id("v"), K = F.Id("K");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A flux-pi hopping operator on a Klein-bottle grid with an even number of vertices has either no "
          + "zero modes or exactly two. The two holonomies decide which case occurs, and the zero modes "
          + "have explicit formulas and supports.",
        H("Zero modes on the Klein-bottle grid"),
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
            Paragraph(Text("A zero mode is a nonzero function in the kernel of D(s). The three theorems below give "
                + "the kernel for the reference weight by formulas, the dimension of the kernel for every "
                + "weight, and the vertices at which the zero modes live. The space K(h,κ) consists of the "
                + "functions f on the integer points of the plane with f(u+n,v) = h f(u,v) and f(−u,v+m) = "
                + "κ f(u,v). So K(1,1) is the space of functions on the grid. The hopping operator on "
                + "K(h,κ) for the weight s is written with the indices h and κ.")),
            Theorem("kernel-in-the-reference-gauge", "klein_kernel", "The kernel for the reference weight",
                Rows(
                    Seq(Every(Naturals, n, m), D(1), Sp, Leq, Sp, n, Sp, Rightarrow, Sp, D(1), Sp, Leq, Sp, m,
                        Sp, Rightarrow, Sp, n, Sp, F.Text, Grp(Sp, F.Id("even")), Sp, Rightarrow),
                    Seq(Quad, Sp, Open, Sp, m, Sp, F.Text, Grp(Sp, F.Id("even")), Sp, Rightarrow),
                    Seq(Quad, Quad, Sp, Kf(Seq(Open, Minus, D(1), Close, Caret, Grp(m, Slash, D(2)))), Sp, Eq,
                        Sp, Op("span"), Sp, OpenBrace, Sp, Op("cos"), Open, F.Pi, Sp, u, Slash, D(2), Close,
                        Sp, Op("cos"), Open, F.Pi, Sp, v, Slash, D(2), Close, Comma, SemiSpace, Op("cos"),
                        Open, F.Pi, Sp, u, Slash, D(2), Close, Sp, F.Sin, Open, F.Pi, Sp, v, Slash, D(2),
                        Close, Sp, CloseBrace),
                    Seq(Quad, Quad, Sp, Land, SemiSpace, Kf(Seq(Minus, Open, Minus, D(1), Close, Caret, Grp(m,
                        Slash, D(2)))), Sp, Eq, Sp, Op("span"), Sp, OpenBrace, Sp, F.Sin, Open, F.Pi, Sp, u,
                        Slash, D(2), Close, Sp, F.Sin, Open, F.Pi, Sp, v, Slash, D(2), Close, Comma, SemiSpace,
                        F.Sin, Open, F.Pi, Sp, u, Slash, D(2), Close, Sp, Op("cos"), Open, F.Pi, Sp, v, Slash,
                        D(2), Close, Sp, CloseBrace, Sp, Close),
                    Seq(Quad, Sp, Land, SemiSpace, Open, Sp, m, Sp, F.Text, Grp(Sp, F.Id("odd")), Sp,
                        Rightarrow, Sp, Every(Seq(OpenBrace, D(1), Comma, Minus, D(1), CloseBrace),
                        SigmaLower)),
                    Seq(Quad, Quad, Sp, Kf(Seq(i, Sp, SigmaLower, Sp, Open, Minus, D(1), Close, Caret,
                        Grp(Open, m, Minus, D(1), Close, Slash, D(2)))), Sp, Eq, Sp, Op("span"), Sp, OpenBrace,
                        Sp, Op("cos"), Open, F.Pi, Sp, u, Slash, D(2), Close, Thin, e, Caret, Grp(i, Sp,
                        SigmaLower, Sp, F.Pi, Sp, v, Slash, D(2)), Comma, SemiSpace, F.Sin, Open, F.Pi, Sp, u,
                        Slash, D(2), Close, Thin, e, Caret, Grp(Minus, i, Sp, SigmaLower, Sp, F.Pi, Sp, v,
                        Slash, D(2)), Sp, CloseBrace, Sp, Close)),
                AssessedProvenance.FromRepo(),
                Paragraph(Text("Here r is the reference weight, which for even n is 1 on the horizontal edges and "
                    + "(−1) to the power u on the vertical edges starting at (u,v). The functions in the "
                    + "spans are functions of (u,v), and the spans are complex. The operator has the row "
                    + "factor h = (−1) to the power n/2 in all three lines, and the column factor varies.")),
                Paragraph(Text("Because of flux π, the square of the operator is the sum of the squares of its "
                    + "horizontal and its vertical part, and both parts are Hermitian. So a function lies "
                    + "in the kernel exactly if both parts vanish on it, which means that it changes its "
                    + "sign under u ↦ u+2 and under v ↦ v+2. Such a function is determined by its values on "
                    + "the four points with coordinates 0 and 1. The gluing condition then cuts the number "
                    + "of free values from four to two."))),
            Theorem("number-of-klein-zero-modes", "klein_nullity", "The number of zero modes",
                Rows(
                    Seq(Every(Naturals, n, m), D(1), Sp, Leq, Sp, n, Sp, Rightarrow, Sp, D(1), Sp, Leq, Sp, m,
                        Sp, Rightarrow, Sp, n, m, Sp, F.Text, Grp(Sp, F.Id("even")), Sp, Rightarrow, Sp,
                        Every(Fn("KleinFluxWeight", n, m), s)),
                    Seq(Quad, Sp, Nul(At(F.Id("D"), s)), Sp, Eq, Sp, Begin, Grp(F.Id("cases")), Sp, D(2),
                        Comma, Sp, Amp, Sp, n, Sp, F.Text, Grp(Sp, F.Id("even")), Sp, Land, Sp, At(h, s), Sp,
                        Eq, Sp, Open, Minus, D(1), Close, Caret, Grp(n, Slash, D(2)), Sp, Land, Sp, At(Kappa,
                        s), Caret, Grp(D(2)), Sp, Eq, Sp, Open, Minus, D(1), Close, Caret, Grp(m), Sp,
                        RowBreak, Sp, D(0), Comma, Sp, Amp, Sp, F.Text, Grp(F.Id("otherwise")), Sp, End,
                        Grp(F.Id("cases"))),
                    Seq(Quad, Sp, Land, SemiSpace, Open, Sp, s, Sp, F.Text, Grp(Sp, F.Id("real")), Sp,
                        Rightarrow, Sp, Nul(At(F.Id("D"), s)), Sp, Eq, Sp, Begin, Grp(F.Id("cases")), Sp, D(2),
                        Comma, Sp, Amp, Sp, n, Sp, F.Text, Grp(Sp, F.Id("even")), Sp, Land, Sp, m, Sp, F.Text,
                        Grp(Sp, F.Id("even")), Sp, Land, Sp, At(h, s), Sp, Eq, Sp, Open, Minus, D(1), Close,
                        Caret, Grp(n, Slash, D(2)), Sp, RowBreak, Sp, D(0), Comma, Sp, Amp, Sp, F.Text,
                        Grp(F.Id("otherwise")), Sp, End, Grp(F.Id("cases")), Sp, Close)),
                AssessedProvenance.FromLiterature(SeibergZhang),
                Paragraph(Text("A weight is real if all its values are 1 or −1. Then κ(s) is a sign and "
                    + "its square is 1, which explains the second line. Of the four real classes on a "
                    + "grid with even n and m, two are singular and two are invertible, and the column "
                    + "holonomy plays no role. If exactly one of n and m is odd, then every real weight "
                    + "gives an invertible operator.")),
                Paragraph(Text("N. Seiberg and W. Zhang list the number 2 for the singular boundary "
                    + "conditions of staggered lattice fermions on Klein bottles with even nm, in Table 4 "
                    + "of their paper. The formula above gives the number for every grid size with even "
                    + "nm and for all complex weights with flux π.")),
                Paragraph(Text("For odd nm the number can be 1, as another entry of the same table shows. "
                    + "The smallest example is n = m = 1 with a(0,0) = b(0,0) = i. Each loop contributes "
                    + "i − i = 0, so the operator on the one-dimensional space of functions is zero. This "
                    + "example is computed by hand and is not part of the theorem."))),
            Theorem("supports-of-klein-zero-modes", "klein_zero_modes", "Where the zero modes live",
                Rows(
                    Seq(Every(Naturals, n, m), D(1), Sp, Leq, Sp, n, Sp, Rightarrow, Sp, D(1), Sp, Leq, Sp, m,
                        Sp, Rightarrow, Sp, n, Sp, F.Text, Grp(Sp, F.Id("even")), Sp, Rightarrow),
                    Seq(Quad, Sp, Every(Fn("KleinFluxWeight", n, m), s), At(h, s), Sp, Eq, Sp, Open, Minus,
                        D(1), Close, Caret, Grp(n, Slash, D(2)), Sp, Rightarrow),
                    Seq(Quad, Sp, Open, Sp, m, Sp, F.Text, Grp(Sp, F.Id("even")), Sp, Rightarrow, Sp, At(Kappa,
                        s), Sp, Eq, Sp, Open, Minus, D(1), Close, Caret, Grp(m, Slash, D(2)), Sp, Rightarrow,
                        Sp, Exist(Kl(D(1), D(1)), F.Psi, F.Xi), Op("Ker"), Sp, At(F.Id("D"), s), Sp, Eq, Sp,
                        Op("span"), Sp, OpenBrace, F.Psi, Comma, F.Xi, CloseBrace),
                    Seq(Quad, Quad, Sp, Land, SemiSpace, Open, Sp, Every(Integers, u, v), Abs(At(F.Psi, u, v)),
                        Sp, Eq, Sp, Begin, Grp(F.Id("cases")), Sp, D(1), Comma, Sp, Amp, Sp, u, Sp, F.Text,
                        Grp(Sp, F.Id("even")), Comma, SemiSpace, v, Sp, F.Text, Grp(Sp, F.Id("even")), Sp,
                        RowBreak, Sp, D(0), Comma, Sp, Amp, Sp, F.Text, Grp(F.Id("otherwise")), Sp, End,
                        Grp(F.Id("cases")), SemiSpace, Land, SemiSpace, Abs(At(F.Xi, u, v)), Sp, Eq, Sp, Begin,
                        Grp(F.Id("cases")), Sp, D(1), Comma, Sp, Amp, Sp, u, Sp, F.Text, Grp(Sp, F.Id("even")),
                        Comma, SemiSpace, v, Sp, F.Text, Grp(Sp, F.Id("odd")), Sp, RowBreak, Sp, D(0), Comma,
                        Sp, Amp, Sp, F.Text, Grp(F.Id("otherwise")), Sp, End, Grp(F.Id("cases")), Sp, Close,
                        Sp, Close),
                    Seq(Quad, Sp, Land, SemiSpace, Open, Sp, m, Sp, F.Text, Grp(Sp, F.Id("even")), Sp,
                        Rightarrow, Sp, At(Kappa, s), Sp, Eq, Sp, Minus, Open, Minus, D(1), Close, Caret,
                        Grp(m, Slash, D(2)), Sp, Rightarrow, Sp, Exist(Kl(D(1), D(1)), F.Psi, F.Xi), Op("Ker"),
                        Sp, At(F.Id("D"), s), Sp, Eq, Sp, Op("span"), Sp, OpenBrace, F.Psi, Comma, F.Xi,
                        CloseBrace),
                    Seq(Quad, Quad, Sp, Land, SemiSpace, Open, Sp, Every(Integers, u, v), Abs(At(F.Psi, u, v)),
                        Sp, Eq, Sp, Begin, Grp(F.Id("cases")), Sp, D(1), Comma, Sp, Amp, Sp, u, Sp, F.Text,
                        Grp(Sp, F.Id("odd")), Comma, SemiSpace, v, Sp, F.Text, Grp(Sp, F.Id("odd")), Sp,
                        RowBreak, Sp, D(0), Comma, Sp, Amp, Sp, F.Text, Grp(F.Id("otherwise")), Sp, End,
                        Grp(F.Id("cases")), SemiSpace, Land, SemiSpace, Abs(At(F.Xi, u, v)), Sp, Eq, Sp, Begin,
                        Grp(F.Id("cases")), Sp, D(1), Comma, Sp, Amp, Sp, u, Sp, F.Text, Grp(Sp, F.Id("odd")),
                        Comma, SemiSpace, v, Sp, F.Text, Grp(Sp, F.Id("even")), Sp, RowBreak, Sp, D(0), Comma,
                        Sp, Amp, Sp, F.Text, Grp(F.Id("otherwise")), Sp, End, Grp(F.Id("cases")), Sp, Close,
                        Sp, Close),
                    Seq(Quad, Sp, Land, SemiSpace, Open, Sp, m, Sp, F.Text, Grp(Sp, F.Id("odd")), Sp,
                        Rightarrow, Sp, At(Kappa, s), Caret, Grp(D(2)), Sp, Eq, Sp, Minus, D(1), Sp,
                        Rightarrow, Sp, Exist(Kl(D(1), D(1)), F.Psi, F.Xi), Op("Ker"), Sp, At(F.Id("D"), s),
                        Sp, Eq, Sp, Op("span"), Sp, OpenBrace, F.Psi, Comma, F.Xi, CloseBrace),
                    Seq(Quad, Quad, Sp, Land, SemiSpace, Open, Sp, Every(Integers, u, v), Abs(At(F.Psi, u, v)),
                        Sp, Eq, Sp, Begin, Grp(F.Id("cases")), Sp, D(1), Comma, Sp, Amp, Sp, u, Sp, F.Text,
                        Grp(Sp, F.Id("even")), Sp, RowBreak, Sp, D(0), Comma, Sp, Amp, Sp, u, Sp, F.Text,
                        Grp(Sp, F.Id("odd")), Sp, End, Grp(F.Id("cases")), SemiSpace, Land, SemiSpace,
                        Abs(At(F.Xi, u, v)), Sp, Eq, Sp, Begin, Grp(F.Id("cases")), Sp, D(1), Comma, Sp, Amp,
                        Sp, u, Sp, F.Text, Grp(Sp, F.Id("odd")), Sp, RowBreak, Sp, D(0), Comma, Sp, Amp, Sp, u,
                        Sp, F.Text, Grp(Sp, F.Id("even")), Sp, End, Grp(F.Id("cases")), Sp, Close, Sp, Close)),
                AssessedProvenance.FromRepo(),
                Paragraph(Text("For even m the grid has a checkerboard colouring, and the vertices of one colour are "
                    + "those with even u+v. In both cases one zero mode lives on each colour, on a quarter "
                    + "of all vertices. If κ(s) = (−1) to the power m/2, both live on the even columns, and "
                    + "for the other sign both live on the odd columns.")),
                Paragraph(Text("The absolute values do not depend on the gauge, because the zero modes of s are the "
                    + "zero modes of the reference operator multiplied by phases."))))));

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

    private static Formula Kl(Formula first, Formula second) =>
        Seq(Mathcal, Grp(K), Underscore, Grp(n, Comma, m), Open, first, Comma, second, Close);

    private static Formula Abs(Formula first) => Seq(Lvert, Sp, first, Sp, Rvert);

    private static Formula Dop(Formula first, Formula second) => At(Sub(F.Id("D"), first), second);

    private static Formula Nul(Formula first) => Seq(Op("dim"), Sp, Op("Ker"), Sp, first);

    private static Formula Kf(Formula first) =>
        Seq(Op("Ker"), Sp, Dop(Seq(Open, Minus, D(1), Close, Caret, Grp(n, Slash, D(2)), Comma, first), r));
}
