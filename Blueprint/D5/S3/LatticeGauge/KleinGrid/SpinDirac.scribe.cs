using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LatticeGauge.KleinGrid;

internal sealed class SpinDiracDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/LatticeGauge/KleinGrid/SpinDirac.";

    private static readonly Formula
        c = F.Id("c"), f = F.Id("f"), g = F.Id("g"), h = F.Id("h"), i = F.Id("i"), m = F.Id("m"),
        n = F.Id("n"), s = F.Id("s"), t = F.Id("t"), u = F.Id("u"), v = F.Id("v"), K = F.Id("K"),
        S = F.Id("S");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "If the number of lattice points in the first direction is even, the lattice Dirac operator on "
          + "the flat Klein bottle with a pin structure splits into two hopping operators with flux pi, "
          + "and it has zero modes only for the two pin-plus structures that are periodic under the "
          + "translation in the first direction.",
        H("The lattice Dirac operator on the flat Klein bottle"),
        Blocks(
            Paragraph(Text("The Dirac operator is a first-order differential operator on fields with two components, "
                + "called spinors. On a square lattice the derivatives are replaced by differences of the "
                + "values at the two neighbours in each direction. The two directions are coupled to two "
                + "anticommuting Hermitian 2 × 2 matrices with square 1, written γ with the index 1 or 2.")),
            Paragraph(Text("On the flat Klein bottle the plane lattice is glued by (u,v) ↦ (u+n,v) and by (u,v) ↦ "
                + "(−u,v+m). A pin structure tells how spinors are glued. It is given by a sign ε for the "
                + "first map and by a number c for the second one, where c² = 1 for type pin⁺ and c² = −1 "
                + "for type pin⁻.")),
            Definition("klein-spinors", "spinorSpace", "Spinors on the Klein bottle",
                Rows(
                    Seq(Every(Naturals, n, m), Forall, Sp, Gam(D(2)), Sp, InMacro, Sp, Mat, Comma, SemiSpace,
                        Every(Complexes, Varepsilon, c), Spin, Sp, Eq, Sp, OpenBrace, Sp, F.Psi, Sp, Colon, Sp,
                        Integers, Caret, Grp(D(2)), Sp, To, Sp, Complexes, Caret, Grp(D(2)), Sp, Mid, Sp,
                        Every(Integers, u, v)),
                    Seq(Quad, Sp, At(F.Psi, Seq(u, Plus, n), v), Sp, Eq, Sp, Varepsilon, Sp, At(F.Psi, u, v),
                        SemiSpace, Land, SemiSpace, At(F.Psi, Seq(Minus, u), Seq(v, Plus, m)), Sp, Eq, Sp, c,
                        Thin, Gam(D(2)), Sp, At(F.Psi, u, v), Sp, CloseBrace)),
                Paragraph(Text("The second matrix commutes with itself and anticommutes with the first one, so "
                    + "multiplication by it covers the reflection of the first direction."))),
            Definition("lattice-dirac-difference", "diracHop", "The difference operator",
                Rows(
                    Seq(Forall, Sp, Gam(D(1)), Comma, Gam(D(2)), Sp, InMacro, Sp, Mat, Comma, SemiSpace,
                        Forall, Sp, F.Psi, Sp, Colon, Sp, Integers, Caret, Grp(D(2)), Sp, To, Sp, Complexes,
                        Caret, Grp(D(2)), Comma, SemiSpace, Every(Integers, u, v)),
                    Seq(Quad, Sp, Open, Mathcal, Grp(F.Id("D")), Sp, F.Psi, Close, Open, u, Comma, v, Close,
                        Sp, Eq, Sp, Minus, i, Sp, Open, Sp, Gam(D(1)), Sp, Open, Sp, At(F.Psi, Seq(u, Plus,
                        D(1)), v), Sp, Minus, Sp, At(F.Psi, Seq(u, Minus, D(1)), v), Sp, Close, Sp, Plus, Sp,
                        Gam(D(2)), Sp, Open, Sp, At(F.Psi, u, Seq(v, Plus, D(1))), Sp, Minus, Sp, At(F.Psi, u,
                        Seq(v, Minus, D(1))), Sp, Close, Sp, Close)),
                Paragraph(Text("Up to a factor this is the usual symmetric difference quotient. The factor −i makes "
                    + "the operator Hermitian."))),
            Definition("lattice-dirac-operator", "dirac", "The lattice Dirac operator",
                Rows(
                    Seq(Forall, Sp, Gam(D(1)), Comma, Gam(D(2)), Sp, InMacro, Sp, Mat, Comma, SemiSpace,
                        Fn("IsCliffordPair", Gam(D(1)), Gam(D(2))), Sp, Rightarrow, Sp, Every(Naturals, n, m),
                        Every(Complexes, Varepsilon, c), Forall, Sp, F.Psi, Sp, InMacro, Sp, Spin, Comma),
                    Seq(Quad, Sp, Dir, Sp, Colon, Sp, Spin, Sp, To, Sp, Spin, Comma, Sp, Quad, Sp, Dir, Sp,
                        F.Psi, Sp, Eq, Sp, Mathcal, Grp(F.Id("D")), Sp, F.Psi)),
                Paragraph(Text("The difference operator maps spinors with the gluing conditions for (ε,c) to "
                    + "spinors with the same conditions. The hypothesis on the two matrices says that they "
                    + "are Hermitian with square 1 and anticommute."))),
            Paragraph(Text("The comparison uses the Klein-bottle grid with the same gluing maps. Its functions are "
                + "the complex functions f on the integer points with f(u+n,v) = f(u,v) and f(−u,v+m) = "
                + "f(u,v), and they form the space K(1,1). A weight s with flux π gives a number of modulus "
                + "one to every directed edge such that the product around every unit square is −1. The "
                + "hopping operator D(s) sums the values at the four neighbours with these weights. The "
                + "holonomies h(s) and κ(s) are the products of the weights along the row v = 0 and along "
                + "the column u = 0.")),
            Theorem("spin-diagonalisation", "dirac_equiv", "The Dirac operator splits into two hopping operators",
                Rows(
                    Seq(Every(Naturals, n, m), n, Sp, F.Text, Grp(Sp, F.Id("even")), Sp, Rightarrow, Sp,
                        Forall, Sp, Gam(D(1)), Comma, Gam(D(2)), Sp, InMacro, Sp, Mat, Comma, SemiSpace,
                        Fn("IsCliffordPair", Gam(D(1)), Gam(D(2))), Sp, Rightarrow, Sp, Every(Complexes,
                        Varepsilon, c)),
                    Seq(Quad, Sp, Every(Fn("KleinFluxWeight", n, m), s, t), At(h, s), Sp, Eq, Sp, Varepsilon,
                        Sp, Open, Minus, D(1), Close, Caret, Grp(n, Slash, D(2)), Sp, Rightarrow, Sp, At(h, t),
                        Sp, Eq, Sp, Varepsilon, Sp, Open, Minus, D(1), Close, Caret, Grp(n, Slash, D(2)), Sp,
                        Rightarrow),
                    Seq(Quad, Sp, At(Kappa, s), Sp, Eq, Sp, c, Thin, i, Caret, Grp(Minus, m), Sp, Rightarrow,
                        Sp, At(Kappa, t), Sp, Eq, Sp, Minus, Open, Minus, D(1), Close, Caret, Grp(m), Sp, c,
                        Thin, i, Caret, Grp(Minus, m), Sp, Rightarrow),
                    Seq(Quad, Quad, Sp, Exists, Sp, F.Phi, Sp, InMacro, Sp, Fn("Iso", Seq(Kl(D(1), D(1)), Sp,
                        Times, Sp, Kl(D(1), D(1))), Spin), Comma, SemiSpace, Every(Kl(D(1), D(1)), f, g)),
                    Seq(Quad, Quad, Quad, Sp, Open, Sp, Every(Integers, u, v), Vert, Sp, At(F.Phi, f, g), Open,
                        u, Comma, v, Close, Sp, Vert, Caret, Grp(D(2)), Sp, Eq, Sp, Abs(At(f, u, v)), Caret,
                        Grp(D(2)), Sp, Plus, Sp, Abs(At(g, u, v)), Caret, Grp(D(2)), Sp, Close),
                    Seq(Quad, Quad, Quad, Sp, Land, SemiSpace, Dir, Sp, At(F.Phi, f, g), Sp, Eq, Sp, At(F.Phi,
                        Seq(At(F.Id("D"), s), Sp, f), Seq(At(F.Id("D"), t), Sp, g)))),
                AssessedProvenance.FromRepo(),
                Paragraph(Text("Iso denotes the set of linear isomorphisms. The first line of the conclusion says "
                    + "that the isomorphism preserves the length at every vertex, so it is unitary. For "
                    + "even m the two hopping operators have the column holonomies c(−1) to the power m/2 "
                    + "and its negative. For odd m the two holonomies agree, and one can take t = s, so the "
                    + "Dirac operator is two copies of one hopping operator.")),
                Paragraph(Text("The proof is the spin diagonalisation of staggered lattice fermions. Write the "
                    + "spinor at (u,v) as the product of i to the power u+v, the first matrix to the power "
                    + "u, the second matrix to the power v, and a new spinor. The matrices then disappear "
                    + "from the operator, and the anticommutation leaves a sign on the vertical edges that "
                    + "gives flux π. The gluing conditions keep one matrix, whose two eigenvectors "
                    + "separate the two components.")),
                Paragraph(Text("The number n has to be even. For n = 1, m = 2 and ε = c = 1 the Dirac operator "
                    + "has a kernel of dimension 2, while every hopping operator with flux π on this grid is "
                    + "invertible, so there is no such splitting."))),
            Theorem("zero-modes-of-the-dirac-operator", "dirac_zero_modes", "Which pin structures have zero modes",
                Rows(
                    Seq(Every(Naturals, n, m), D(1), Sp, Leq, Sp, n, Sp, Rightarrow, Sp, D(1), Sp, Leq, Sp, m,
                        Sp, Rightarrow, Sp, n, Sp, F.Text, Grp(Sp, F.Id("even")), Sp, Rightarrow, Sp, Forall,
                        Sp, Gam(D(1)), Comma, Gam(D(2)), Sp, InMacro, Sp, Mat, Comma, SemiSpace,
                        Fn("IsCliffordPair", Gam(D(1)), Gam(D(2))), Sp, Rightarrow),
                    Seq(Quad, Sp, Every(Complexes, Varepsilon, c), Abs(c), Sp, Eq, Sp, D(1), Sp, Rightarrow),
                    Seq(Quad, Quad, Sp, Op("dim"), Sp, Op("Ker"), Sp, Dir, Sp, Eq, Sp, Begin,
                        Grp(F.Id("cases")), Sp, D(4), Comma, Sp, Amp, Sp, Varepsilon, Sp, Eq, Sp, D(1), Sp,
                        Land, Sp, c, Caret, Grp(D(2)), Sp, Eq, Sp, D(1), Sp, RowBreak, Sp, D(0), Comma, Sp,
                        Amp, Sp, F.Text, Grp(F.Id("otherwise")), Sp, End, Grp(F.Id("cases")))),
                AssessedProvenance.FromRepo(),
                Paragraph(Text("The eight pin structures are the cases ε = ±1 with c = ±1 or c = ±i. "
                    + "Exactly two of them have zero modes. They are of type pin⁺, and the spinors are "
                    + "periodic along the first direction, the direction that is reflected. This holds "
                    + "for all sizes n × m with even n. If ε is not 1 or −1, the gluing rules are "
                    + "compatible only for the spinor that is zero everywhere, so the kernel is zero as "
                    + "well.")),
                Paragraph(Text("By the splitting, the kernel is the sum of the kernels of two hopping operators with "
                    + "flux π on the Klein-bottle grid. Such an operator has a kernel of dimension two if "
                    + "the row holonomy is (−1) to the power n/2 and the square of the column holonomy is "
                    + "(−1) to the power m, and it is invertible otherwise. The first condition gives ε = 1 "
                    + "and the second one gives c² = 1.")),
                Paragraph(Text("In the continuum the constant spinors that are fixed by the second gluing "
                    + "matrix play the same role. The lattice operator doubles each direction, which "
                    + "multiplies their number by four.")),
                Paragraph(Text("Two examples show that the hypotheses on n and c are needed. For n = m = "
                    + "1 and ε = c = 1 the operator is zero and the kernel has dimension 2. For n = 4, m "
                    + "= 1, ε = 1 and c = √2 − 1, a number of modulus different from 1, the kernel has "
                    + "dimension 2 although c² is not 1. The first example is computed by hand, the "
                    + "second one numerically, and they are not part of the theorem."))))));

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

    private static Formula Abs(Formula first) => Seq(Lvert, Sp, first, Sp, Rvert);

    private static Formula Mat => Seq(Complexes, Caret, Grp(D(2), Sp, Times, Sp, D(2)));

    private static Formula Gam(Formula first) => Sub(GammaLower, first);

    private static Formula Spin =>
        Seq(Mathcal, Grp(S), Underscore, Grp(n, Comma, m), Open, Varepsilon, Comma, c, Close);

    private static Formula Dir => Seq(Mathcal, Grp(F.Id("D")), Underscore, Grp(Varepsilon, Comma, c));
}
