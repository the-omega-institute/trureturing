using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LatticeGauge.KleinGrid;

internal sealed class TorusModesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/LatticeGauge/KleinGrid/TorusModes.";

    private static LibraryNoteRef SeibergZhang => LibraryNoteRef.Create("D5/L/LatticeGauge/seibergzhang2026staggered");

    private static readonly Formula
        e = F.Id("e"), h = F.Id("h"), i = F.Id("i"), m = F.Id("m"), n = F.Id("n"), p = F.Id("p"),
        q = F.Id("q"), s = F.Id("s"), u = F.Id("u"), v = F.Id("v"), x = F.Id("x"), y = F.Id("y");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "On a torus grid with even sides a flux-pi hopping operator is singular in exactly one gauge "
          + "class, where it has four zero modes, and its gap has a closed formula.",
        H("Zero modes and gap on the torus grid"),
        Blocks(
            Paragraph(Text("The n × m torus grid has the integer points (u,v) as vertices, where (u,v) is identified "
                + "with (u+n,v) and with (u,v+m). A weight s gives a complex number a(u,v) to the edge from "
                + "(u,v) to (u+1,v) and a complex number b(u,v) to the edge from (u,v) to (u,v+1), with the "
                + "same periodicity, and the complex conjugate to the reversed edge. The hopping operator "
                + "D(s) replaces the value of a function at a vertex by the weighted sum of its values at "
                + "the four neighbours.")),
            Paragraph(Text("The weight has flux π if all weights have modulus one and their product around every "
                + "unit square is −1. Its holonomies are the product h(s) of the weights along the row v = "
                + "0 from u = 0 to u = n, and the product κ(s) along the column u = 0 from v = 0 to v = m.")),
            Paragraph(Text("Both sides are even in the theorems below. The first theorem describes the "
                + "kernel, and the second one gives the least absolute value of an eigenvalue.")),
            Theorem("torus-zero-modes", "torus_zero_modes", "Zero modes on the torus",
                Rows(
                    Seq(Every(Naturals, n, m), D(1), Sp, Leq, Sp, n, Sp, Rightarrow, Sp, D(1), Sp, Leq, Sp, m,
                        Sp, Rightarrow, Sp, n, Sp, F.Text, Grp(Sp, F.Id("even")), Sp, Rightarrow, Sp, m, Sp,
                        F.Text, Grp(Sp, F.Id("even")), Sp, Rightarrow, Sp, Every(Fn("TorusFluxWeight", n, m),
                        s)),
                    Seq(Quad, Sp, Op("dim"), Sp, Op("Ker"), Sp, At(F.Id("D"), s), Sp, Eq, Sp, Begin,
                        Grp(F.Id("cases")), Sp, D(4), Comma, Sp, Amp, Sp, At(h, s), Sp, Eq, Sp, Open, Minus,
                        D(1), Close, Caret, Grp(n, Slash, D(2)), Sp, Land, Sp, At(Kappa, s), Sp, Eq, Sp, Open,
                        Minus, D(1), Close, Caret, Grp(m, Slash, D(2)), Sp, RowBreak, Sp, D(0), Comma, Sp, Amp,
                        Sp, F.Text, Grp(F.Id("otherwise")), Sp, End, Grp(F.Id("cases"))),
                    Seq(Quad, Sp, Land, SemiSpace, Open, Sp, At(h, s), Sp, Eq, Sp, Open, Minus, D(1), Close,
                        Caret, Grp(n, Slash, D(2)), Sp, Rightarrow, Sp, At(Kappa, s), Sp, Eq, Sp, Open, Minus,
                        D(1), Close, Caret, Grp(m, Slash, D(2)), Sp, Rightarrow),
                    Seq(Quad, Quad, Sp, Exists, Sp, F.Text, Grp(Sp, F.Id("basis"), Sp), Sp, Open, Sp,
                        Sub(F.Psi, Seq(p, Comma, q)), Sp, Close, Underscore, Grp(p, Comma, q, Sp, InMacro, Sp,
                        OpenBrace, D(0), Comma, D(1), CloseBrace), Sp, F.Text, Grp(Sp, F.Id("of"), Sp), Sp,
                        Op("Ker"), Sp, At(F.Id("D"), s), Comma, SemiSpace, Every(Seq(OpenBrace, D(0), Comma,
                        D(1), CloseBrace), p, q), Every(Integers, u, v)),
                    Seq(Quad, Quad, Quad, Sp, Abs(At(Sub(F.Psi, Seq(p, Comma, q)), u, v)), Sp, Eq, Sp, Begin,
                        Grp(F.Id("cases")), Sp, D(1), Comma, Sp, Amp, Sp, u, Sp, Minus, Sp, p, Sp, F.Text,
                        Grp(Sp, F.Id("even")), Comma, SemiSpace, v, Sp, Minus, Sp, q, Sp, F.Text, Grp(Sp,
                        F.Id("even")), Sp, RowBreak, Sp, D(0), Comma, Sp, Amp, Sp, F.Text,
                        Grp(F.Id("otherwise")), Sp, End, Grp(F.Id("cases")), Sp, Close)),
                AssessedProvenance.FromLiterature(SeibergZhang),
                Paragraph(Text("The gauge classes of the weights with flux π are given by their two holonomies, so "
                    + "exactly one class is singular. For the real weights this is one of four classes. In "
                    + "the singular class there is one zero mode for each residue class of (u,v) modulo 2, "
                    + "so two zero modes live on each colour of the checkerboard.")),
                Paragraph(Text("As on the Klein-bottle grid, after a gauge transformation the kernel consists of the "
                    + "functions that change the sign under u ↦ u+2 and under v ↦ v+2. Both gluing maps "
                    + "are translations, so the four values at the points with coordinates 0 and 1 are free "
                    + "if the holonomies match, and all are zero otherwise.")),
                Paragraph(Text("The number 4 for this case is contained in Table 3 of the paper of N. "
                    + "Seiberg and W. Zhang on staggered lattice fermions.")),
                Paragraph(Text("The evenness of the sides cannot be dropped. On the grid with n = 1 and m "
                    + "= 2 the weight with a(0,0) = i, a(0,1) = −i, b(0,0) = 1 and b(0,1) = −1 has flux "
                    + "π. Its operator is zero, because each horizontal loop contributes i − i and the "
                    + "two vertical edges cancel. So the kernel has dimension 2, which agrees with the "
                    + "entry for one odd side in the same table. This example is computed by hand and is "
                    + "not part of the theorem."))),
            Theorem("torus-grid-gap", "torus_gap", "The gap on the torus",
                Rows(
                    Seq(Every(Naturals, n, m), D(1), Sp, Leq, Sp, n, Sp, Rightarrow, Sp, D(1), Sp, Leq, Sp, m,
                        Sp, Rightarrow, Sp, n, Sp, F.Text, Grp(Sp, F.Id("even")), Sp, Rightarrow, Sp, m, Sp,
                        F.Text, Grp(Sp, F.Id("even")), Sp, Rightarrow, Sp, Every(Fn("TorusFluxWeight", n, m),
                        s)),
                    Seq(Quad, Sp, Open, Sp, Every(Reals, Alpha, Beta), At(h, s), Sp, Eq, Sp, e, Caret,
                        Grp(D(2), Sp, i, Sp, Alpha), Sp, Rightarrow, Sp, At(Kappa, s), Sp, Eq, Sp, e, Caret,
                        Grp(D(2), Sp, i, Sp, Beta), Sp, Rightarrow),
                    Seq(Quad, Quad, Sp, Gap(At(F.Id("D"), s)), Sp, Eq, Sp, D(2), Sp, Sqrt, Grp(F.Sin, Caret,
                        Grp(D(2)), Sp, Open, Sp, De(Seq(n, Slash, D(2)), Alpha), Sp, Slash, Sp, Open, n, Slash,
                        D(2), Close, Sp, Close, Sp, Plus, Sp, F.Sin, Caret, Grp(D(2)), Sp, Open, Sp, De(Seq(m,
                        Slash, D(2)), Beta), Sp, Slash, Sp, Open, m, Slash, D(2), Close, Sp, Close), Sp, Close),
                    Seq(Quad, Sp, Land, SemiSpace, Open, Sp, s, Sp, F.Text, Grp(Sp, F.Id("real")), Sp,
                        Rightarrow, Sp, Every(Reals, x, y)),
                    Seq(Quad, Quad, Sp, x, Sp, Eq, Sp, Begin, Grp(F.Id("cases")), Sp, D(0), Comma, Sp, Amp, Sp,
                        At(h, s), Sp, Eq, Sp, Open, Minus, D(1), Close, Caret, Grp(n, Slash, D(2)), Sp,
                        RowBreak, Sp, F.Sin, Open, F.Pi, Slash, n, Close, Comma, Sp, Amp, Sp, F.Text,
                        Grp(F.Id("otherwise")), Sp, End, Grp(F.Id("cases")), Sp, Rightarrow, Sp, y, Sp, Eq, Sp,
                        Begin, Grp(F.Id("cases")), Sp, D(0), Comma, Sp, Amp, Sp, At(Kappa, s), Sp, Eq, Sp,
                        Open, Minus, D(1), Close, Caret, Grp(m, Slash, D(2)), Sp, RowBreak, Sp, F.Sin, Open,
                        F.Pi, Slash, m, Close, Comma, Sp, Amp, Sp, F.Text, Grp(F.Id("otherwise")), Sp, End,
                        Grp(F.Id("cases")), Sp, Rightarrow),
                    Seq(Quad, Quad, Sp, Gap(At(F.Id("D"), s)), Sp, Eq, Sp, D(2), Sp, Sqrt, Grp(x, Caret,
                        Grp(D(2)), Sp, Plus, Sp, y, Caret, Grp(D(2))), Sp, Close)),
                AssessedProvenance.FromRepo(),
                Paragraph(Text("Eig denotes the set of eigenvalues, and δ with the index N and the "
                    + "argument t is the distance of t − πN/2 from the integer multiples of π. A weight "
                    + "is real if all its values are 1 or −1.")),
                Paragraph(Text("Plane waves diagonalise the square of the reference operator, with the "
                    + "values 4cos²φ + 4cos²ω for wave numbers φ and ω whose possible values are fixed by "
                    + "the holonomies. In contrast to the Klein-bottle grid, the two wave numbers are "
                    + "independent for every size, so there are no exceptional cases.")),
                Paragraph(Text("The gap formula needs even sides too. For n = 3 and m = 2 the weight with "
                    + "a(u,v) = −i(−1) to the power v and b(u,v) = (−1) to the power v has flux π, h = i "
                    + "and κ = −1. The constant functions are zero modes, while the formula with α = π/4 "
                    + "and β = π/2 would give 2 sin(π/3). This example is computed by hand and is not "
                    + "part of the theorem."))))));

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

    private static Formula Reals => Seq(Mathbb, Grp(F.Id("R")));

    private static Formula Abs(Formula first) => Seq(Lvert, Sp, first, Sp, Rvert);

    private static Formula Gap(Formula first) =>
        Seq(Min, Sp, OpenBrace, Sp, Abs(Nu), Sp, Mid, Sp, Nu, Sp, InMacro, Sp, Fn("Eig", first), Sp,
            CloseBrace);

    private static Formula De(Formula first, Formula second) => At(Sub(DeltaLower, first), second);
}
