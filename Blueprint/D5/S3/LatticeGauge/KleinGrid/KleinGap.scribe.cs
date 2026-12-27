using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LatticeGauge.KleinGrid;

internal sealed class KleinGapDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/LatticeGauge/KleinGrid/KleinGap.";

    private static readonly Formula
        e = F.Id("e"), h = F.Id("h"), i = F.Id("i"), m = F.Id("m"), n = F.Id("n"), s = F.Id("s"), z = F.Id("z");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A closed formula for the smallest absolute value of an eigenvalue of a flux-pi hopping "
          + "operator on a Klein-bottle grid with an even number of vertices, for all holonomies.",
        H("The spectral gap on the Klein-bottle grid"),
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
            Paragraph(Text("For even nm the row holonomy h(s) is a sign, and the column holonomy is the exponential "
                + "of iα for some real α. The absolute values of the eigenvalues of D(s) are twice the "
                + "square roots of cos²θ + cos²φ, where θ runs over the angles for which the exponential of "
                + "inθ is h(s), and φ over the numbers (α+πk)/m. The smallest of them is found by "
                + "minimising the two squares.")),
            Definition("horizontal-gap-angle", "gapA", "The horizontal contribution",
                Rows(
                    Seq(Every(Naturals, n), Every(Complexes, h), Fn("gapA", n, h), Sp, Eq, Sp, Begin,
                        Grp(F.Id("cases")), Sp, F.Sin, Open, F.Pi, Slash, Open, D(2), n, Close, Close, Comma,
                        Sp, Amp, Sp, n, Sp, F.Text, Grp(Sp, F.Id("odd")), Sp, RowBreak, Sp, D(0), Comma, Sp,
                        Amp, Sp, n, Sp, F.Text, Grp(Sp, F.Id("even")), Comma, SemiSpace, h, Sp, Eq, Sp, Open,
                        Minus, D(1), Close, Caret, Grp(n, Slash, D(2)), Sp, RowBreak, Sp, F.Sin, Open, F.Pi,
                        Slash, n, Close, Comma, Sp, Amp, Sp, n, Sp, F.Text, Grp(Sp, F.Id("even")), Comma,
                        SemiSpace, h, Sp, Neq, Sp, Open, Minus, D(1), Close, Caret, Grp(n, Slash, D(2)), Sp,
                        End, Grp(F.Id("cases")))),
                Paragraph(Text("For a sign h this is the least absolute value of the cosine of an angle θ for which "
                    + "the exponential of inθ is h."))),
            Definition("vertical-phase-distance", "phaseDist", "The vertical contribution",
                Rows(
                    Seq(Every(Naturals, m), Every(Reals, Alpha), De(m, Alpha), Sp, Eq, Sp, Min, Underscore,
                        Grp(z, Sp, InMacro, Sp, Integers), Sp, Abs(Seq(Alpha, Sp, Minus, Sp, F.Pi, Sp, m,
                        Slash, D(2), Sp, Minus, Sp, F.Pi, Sp, z)))),
                Paragraph(Text("This is the distance of α − πm/2 from the integer multiples of π, a number between 0 "
                    + "and π/2. The least absolute value of the cosine of the numbers (α+πk)/m is the sine "
                    + "of δ/m."))),
            Theorem("klein-grid-gap", "klein_gap", "The gap for all holonomies",
                Rows(
                    Seq(Every(Naturals, n, m), D(1), Sp, Leq, Sp, n, Sp, Rightarrow, Sp, D(1), Sp, Leq, Sp, m,
                        Sp, Rightarrow, Sp, n, m, Sp, F.Text, Grp(Sp, F.Id("even")), Sp, Rightarrow),
                    Seq(Quad, Sp, Every(Fn("KleinFluxWeight", n, m), s), Every(Reals, Alpha), At(Kappa, s), Sp,
                        Eq, Sp, e, Caret, Grp(i, Sp, Alpha), Sp, Rightarrow),
                    Seq(Quad, Sp, Open, Sp, Open, Sp, n, Sp, Eq, Sp, D(1), Sp, Lor, Sp, Open, Sp, n, Sp, Eq,
                        Sp, D(2), Sp, Land, Sp, At(h, s), Sp, Eq, Sp, D(1), Sp, Close, Sp, Close, Sp, Land, Sp,
                        m, Sp, F.Text, Grp(Sp, F.Id("even")), Sp, Rightarrow),
                    Seq(Quad, Quad, Sp, Gap(At(F.Id("D"), s)), Sp, Eq, Sp, D(2), Sp, Sqrt, Grp(D(1), Sp, Plus,
                        Sp, F.Sin, Caret, Grp(D(2)), Sp, Open, Sp, De(Seq(m, Slash, D(2)), Seq(Alpha, Slash,
                        D(2))), Sp, Slash, Sp, Open, m, Slash, D(2), Close, Sp, Close), Sp, Close),
                    Seq(Quad, Sp, Land, SemiSpace, Open, Sp, Neg, Sp, Open, Sp, Open, Sp, n, Sp, Eq, Sp, D(1),
                        Sp, Lor, Sp, Open, Sp, n, Sp, Eq, Sp, D(2), Sp, Land, Sp, At(h, s), Sp, Eq, Sp, D(1),
                        Sp, Close, Sp, Close, Sp, Land, Sp, m, Sp, F.Text, Grp(Sp, F.Id("even")), Sp, Close,
                        Sp, Rightarrow),
                    Seq(Quad, Quad, Sp, Gap(At(F.Id("D"), s)), Sp, Eq, Sp, D(2), Sp, Sqrt, Grp(Fn("gapA", n,
                        At(h, s)), Caret, Grp(D(2)), Sp, Plus, Sp, F.Sin, Caret, Grp(D(2)), Sp, Open, Sp, De(m,
                        Alpha), Sp, Slash, Sp, m, Sp, Close), Sp, Close)),
                AssessedProvenance.FromRepo(),
                Paragraph(Text("Eig denotes the set of eigenvalues. The second case is the general one. For n ≥ 3 "
                    + "both cosine and sine modes with every relevant angle exist, so the two squares can "
                    + "be minimised independently. In the two exceptional cases the only angles are 0 and "
                    + "π. The sine modes vanish there, so only even k occur, and the minimisation in the "
                    + "vertical direction runs over half as many numbers.")),
                Paragraph(Text("The value is zero exactly when the operator has zero modes, that is for "
                    + "even n, h(s) = (−1) to the power n/2 and δ = 0.")),
                Paragraph(Text("For odd nm the formula fails. The weight with a(0,0) = b(0,0) = i on the "
                    + "grid with one vertex has flux π and the operator zero, while the formula would "
                    + "give at least 2 sin(π/2) = 2. This example is computed by hand and is not part of "
                    + "the theorem."))),
            Theorem("gap-of-real-klein-weights", "klein_real_gap", "The gap for invertible real weights",
                Rows(
                    Seq(Every(Naturals, n, m), D(1), Sp, Leq, Sp, n, Sp, Rightarrow, Sp, D(1), Sp, Leq, Sp, m,
                        Sp, Rightarrow, Sp, n, Sp, F.Text, Grp(Sp, F.Id("even")), Sp, Rightarrow, Sp, m, Sp,
                        F.Text, Grp(Sp, F.Id("even")), Sp, Rightarrow),
                    Seq(Quad, Sp, Every(Fn("KleinFluxWeight", n, m), s), s, Sp, F.Text, Grp(Sp, F.Id("real")),
                        Sp, Rightarrow, Sp, Op("Ker"), Sp, At(F.Id("D"), s), Sp, Eq, Sp, D(0), Sp, Rightarrow),
                    Seq(Quad, Sp, Open, Sp, D(4), Sp, Leq, Sp, n, Sp, Rightarrow, Sp, Gap(At(F.Id("D"), s)),
                        Sp, Eq, Sp, D(2), Sp, F.Sin, Open, F.Pi, Slash, n, Close),
                    Seq(Quad, Quad, Sp, Land, SemiSpace, Op("dim"), Sp, Fn("Ker", Seq(At(F.Id("D"), s), Sp,
                        Minus, Sp, D(2), Sp, F.Sin, Open, F.Pi, Slash, n, Close)), Sp, Eq, Sp, D(2), SemiSpace,
                        Land, SemiSpace, Op("dim"), Sp, Fn("Ker", Seq(At(F.Id("D"), s), Sp, Plus, Sp, D(2), Sp,
                        F.Sin, Open, F.Pi, Slash, n, Close)), Sp, Eq, Sp, D(2), Sp, Close),
                    Seq(Quad, Sp, Land, SemiSpace, Open, Sp, n, Sp, Eq, Sp, D(2), Sp, Rightarrow, Sp,
                        Gap(At(F.Id("D"), s)), Sp, Eq, Sp, Begin, Grp(F.Id("cases")), Sp, D(2), Comma, Sp, Amp,
                        Sp, At(Kappa, s), Sp, Eq, Sp, Open, Minus, D(1), Close, Caret, Grp(m, Slash, D(2)), Sp,
                        RowBreak, Sp, D(2), Sp, Sqrt, Grp(D(1), Sp, Plus, Sp, F.Sin, Caret, Grp(D(2)), Open,
                        F.Pi, Slash, m, Close), Comma, Sp, Amp, Sp, At(Kappa, s), Sp, Eq, Sp, Minus, Open,
                        Minus, D(1), Close, Caret, Grp(m, Slash, D(2)), Sp, End, Grp(F.Id("cases")), Sp, Close)),
                AssessedProvenance.FromRepo(),
                Paragraph(Text("A weight is real if all its values are 1 or −1. The value for n ≥ 4 does "
                    + "not depend on m. It tends to zero as the grid gets wider, and each of the two "
                    + "eigenvalues closest to zero has multiplicity two.")),
                Paragraph(Text("For real weights and even m the number α can be taken as 0 or π, and then "
                    + "δ = 0. An invertible real weight has the row holonomy −(−1) to the power n/2, "
                    + "which leaves the sine of π/n as the only contribution.")),
                Paragraph(Text("The remaining real weights with even nm are covered by the theorem "
                    + "before. For odd n ≥ 3 and even m one has δ = 0 as well, and the gap is 2 "
                    + "sin(π/(2n))."))))));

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

    private static Formula Reals => Seq(Mathbb, Grp(F.Id("R")));

    private static Formula Complexes => Seq(Mathbb, Grp(F.Id("C")));

    private static Formula Abs(Formula first) => Seq(Lvert, Sp, first, Sp, Rvert);

    private static Formula Gap(Formula first) =>
        Seq(Min, Sp, OpenBrace, Sp, Abs(Nu), Sp, Mid, Sp, Nu, Sp, InMacro, Sp, Fn("Eig", first), Sp,
            CloseBrace);

    private static Formula De(Formula first, Formula second) => At(Sub(DeltaLower, first), second);
}
