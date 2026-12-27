using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LatticeGauge.KleinGrid;

internal sealed class KleinSpectrumDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/LatticeGauge/KleinGrid/KleinSpectrum.";

    private static readonly Formula
        a = F.Id("a"), b = F.Id("b"), e = F.Id("e"), f = F.Id("f"), g = F.Id("g"), h = F.Id("h"),
        i = F.Id("i"), k = F.Id("k"), m = F.Id("m"), n = F.Id("n"), s = F.Id("s"), u = F.Id("u"),
        v = F.Id("v"), K = F.Id("K"), T = F.Id("T");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The spectrum with multiplicities of every flux-pi hopping operator on a Klein-bottle grid with "
          + "an even number of vertices, and the decomposition of the operator on the orientation double "
          + "cover.",
        H("The spectrum on the Klein-bottle grid"),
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
            Paragraph(Text("For even nm the row holonomy of a weight with flux π is a sign, and the column holonomy "
                + "can be any phase κ, the exponential of iα. The two theorems describe the spectrum of "
                + "D(s) in terms of h and α, and the relation to the torus of twice the height.")),
            Paragraph(Text("The numbers in the first theorem come from the following trigonometric modes. Put φ(k) = "
                + "(α+πk)/m. For even k let Λ(h,k) be the set of all angles θ in the closed interval from 0 "
                + "to π for which the exponential of inθ is h. For odd k take the same condition in the "
                + "open interval. A mode is the product of cos(θu) for even k, or sin(θu) for odd k, with "
                + "the exponential of iφ(k)v.")),
            Theorem("klein-grid-spectrum", "klein_spectrum", "Spectrum with multiplicities",
                Rows(
                    Seq(Every(Naturals, n, m), D(1), Sp, Leq, Sp, n, Sp, Rightarrow, Sp, D(1), Sp, Leq, Sp, m,
                        Sp, Rightarrow, Sp, n, m, Sp, F.Text, Grp(Sp, F.Id("even")), Sp, Rightarrow),
                    Seq(Quad, Sp, Every(Fn("KleinFluxWeight", n, m), s), Every(Reals, Alpha), At(Kappa, s), Sp,
                        Eq, Sp, e, Caret, Grp(i, Sp, Alpha), Sp, Rightarrow),
                    Seq(Quad, Sp, Open, Sp, Op("Spec"), Open, At(F.Id("D"), s), Caret, Grp(D(2)), Close, Sp,
                        Eq, Sp, OpenBracket, Thin, D(4), Sp, Op("cos"), Caret, Grp(D(2)), Sp, Theta, Sp, Plus,
                        Sp, D(4), Sp, Op("cos"), Caret, Grp(D(2)), Sp, Ph(k), Sp, Mid, Sp, D(0), Sp, Leq, Sp,
                        k, Sp, Lt, Sp, D(2), m, Comma, SemiSpace, Theta, Sp, InMacro, Sp, Tht(At(h, s), k),
                        Thin, CloseBracket, Sp, Close),
                    Seq(Quad, Sp, Land, SemiSpace, Open, Sp, n, Sp, F.Text, Grp(Sp, F.Id("even")), Sp,
                        Rightarrow, Sp, Op("Spec"), Open, At(F.Id("D"), s), Close, Sp, Eq, Sp, OpenBracket,
                        Thin, Pm, Sp, D(2), Sp, Rt, Sp, Mid, Sp, D(0), Sp, Leq, Sp, k, Sp, Lt, Sp, D(2), m,
                        Comma, SemiSpace, Theta, Sp, InMacro, Sp, Tht(At(h, s), k), Comma, SemiSpace, Theta,
                        Sp, Lt, Sp, F.Pi, Slash, D(2), Thin, CloseBracket),
                    Seq(Quad, Quad, Sp, Plus, Sp, OpenBracket, Thin, Open, Minus, D(1), Close, Caret, Grp(k),
                        Thin, D(2), Sp, Op("cos"), Sp, Ph(k), Sp, Mid, Sp, D(0), Sp, Leq, Sp, k, Sp, Lt, Sp,
                        D(2), m, Comma, SemiSpace, F.Pi, Slash, D(2), Sp, InMacro, Sp, Tht(At(h, s), k), Thin,
                        CloseBracket, Sp, Close),
                    Seq(Quad, Sp, Land, SemiSpace, Open, Sp, n, Sp, F.Text, Grp(Sp, F.Id("odd")), Sp,
                        Rightarrow, Sp, Op("Spec"), Open, At(F.Id("D"), s), Close, Sp, Eq, Sp, OpenBracket,
                        Thin, Pm, Sp, D(2), Sp, Rt, Sp, Mid, Sp, D(0), Sp, Leq, Sp, k, Sp, Lt, Sp, m, Comma,
                        SemiSpace, Theta, Sp, InMacro, Sp, Tht(At(h, s), k), Thin, CloseBracket, Sp, Close)),
                AssessedProvenance.FromRepo(),
                Paragraph(Text("Square brackets denote multisets: a value is listed once for every pair (k,θ), and "
                    + "the sign ± lists both signs. Spec is the multiset of the roots of the characteristic "
                    + "polynomial, so the formulas include all multiplicities. The plus sign between two "
                    + "multisets adds the multiplicities.")),
                Paragraph(Text("A phase at every vertex turns D(s) into the reference operator on "
                    + "functions twisted by h(s) and κ(s), and the modes diagonalise the square of that "
                    + "operator. The operator itself pairs the mode with angle θ and the mode with angle "
                    + "π − θ if n is even, and the modes for k and k + m if n is odd. On such a pair it "
                    + "acts by a real symmetric matrix with trace zero and rows (A,B) and (B,−A), where A "
                    + "and B are twice the two cosines up to signs. Its eigenvalues are the two square "
                    + "roots of the sum of the squares of A and B. For even n the modes with θ = π/2 are "
                    + "unpaired, and they are eigenvectors.")),
                Paragraph(Text("The hypothesis that nm is even cannot be dropped. On the grid with one "
                    + "vertex, n = m = 1, the weight with a(0,0) = b(0,0) = i has flux π. Each of the two "
                    + "loops contributes i − i, so the operator is zero and has the single eigenvalue 0. "
                    + "For h = κ = i the first and the third clause would list the value 0 twice. This "
                    + "example is computed by hand and is not part of the theorem."))),
            Definition("lifted-weight", "cover", "The lifted weight",
                Rows(
                    Seq(Every(Naturals, n, m), Every(Fn("KleinWeight", n, m), s), Fn("cover", s), Sp, InMacro,
                        Sp, Fn("TorusWeight", n, Seq(D(2), m)), Comma),
                    Seq(Quad, Sp, Every(Integers, u, v), At(Sub(a, Fn("cover", s)), u, v), Sp, Eq, Sp,
                        At(Sub(a, s), u, v), SemiSpace, Land, SemiSpace, At(Sub(b, Fn("cover", s)), u, v), Sp,
                        Eq, Sp, At(Sub(b, s), u, v))),
                Paragraph(Text("Applying the gluing map (u,v) ↦ (−u,v+m) twice gives the translation by 2m in the "
                    + "vertical direction. So the torus of size n × 2m covers the Klein-bottle grid twice, "
                    + "and every weight lifts to it."))),
            Theorem("orientation-double-cover", "klein_double_cover", "The orientation double cover",
                Rows(
                    Seq(Every(Naturals, n, m), Every(Fn("KleinWeight", n, m), s), Every(Seq(OpenBrace, D(1),
                        Comma, Minus, D(1), CloseBrace), h), Every(Complexes, Kappa)),
                    Seq(Quad, Sp, Open, Sp, Exists, Sp, F.Psi, Sp, InMacro, Sp, Fn("Iso", Seq(Kl(h, Kappa), Sp,
                        Times, Sp, Kl(h, Seq(Minus, Kappa))), Seq(Mathcal, Grp(T), Underscore, Grp(n, Comma,
                        D(2), m), Open, h, Comma, Kappa, Caret, Grp(D(2)), Close)), Comma),
                    Seq(Quad, Quad, Sp, Open, Sp, Every(Kl(h, Kappa), f), Every(Kl(h, Seq(Minus, Kappa)), g),
                        At(F.Psi, f, g), Sp, Eq, Sp, f, Sp, Plus, Sp, g, Sp, Close),
                    Seq(Quad, Quad, Sp, Land, SemiSpace, Open, Sp, Every(Kl(h, Kappa), f), Every(Kl(h,
                        Seq(Minus, Kappa)), g)),
                    Seq(Quad, Quad, Quad, Sp, Dop(Seq(h, Comma, Kappa, Caret, Grp(D(2))), Fn("cover", s)), Sp,
                        At(F.Psi, f, g), Sp, Eq, Sp, At(F.Psi, Seq(Dop(Seq(h, Comma, Kappa), s), Sp, f),
                        Seq(Dop(Seq(h, Comma, Minus, Kappa), s), Sp, g)), Sp, Close, Sp, Close),
                    Seq(Quad, Sp, Land, SemiSpace, Open, Sp, Forall, Sp, F.Id("F"), Sp, Colon, Sp, Plane,
                        Comma, SemiSpace, F.Id("F"), Sp, InMacro, Sp, Kl(h, Kappa), Sp, Leftrightarrow, Sp,
                        F.Id("F"), Sp, InMacro, Sp, Mathcal, Grp(T), Underscore, Grp(n, Comma, D(2), m), Open,
                        h, Comma, Kappa, Caret, Grp(D(2)), Close),
                    Seq(Quad, Quad, Sp, Land, SemiSpace, Every(Integers, u, v), At(F.Id("F"), Seq(Minus, u),
                        Seq(v, Plus, m)), Sp, Eq, Sp, Kappa, Sp, At(F.Id("F"), u, v), Sp, Close)),
                AssessedProvenance.FromRepo(),
                Paragraph(Text("Here K(h,κ) is the space of functions f on the plane grid with f(u+n,v) = h f(u,v) "
                    + "and f(−u,v+m) = κ f(u,v), and T is the corresponding space for the torus, with "
                    + "f(u,v+2m) in place of f(−u,v+m). The operators with two indices are the hopping "
                    + "operators on these spaces, and Iso is the set of linear isomorphisms.")),
                Paragraph(Text("The deck map sends a function F on the double cover to F(−u,v+m). Its "
                    + "square is multiplication by the square of κ, so its eigenvalues are κ and −κ. The "
                    + "theorem splits the operator on the torus according to these two eigenvalues. For κ "
                    + "= 0 all these spaces are zero. Neither flux π nor modulus one is needed here. The "
                    + "condition h = ±1 is needed. For h = i and κ = 1 the two spaces K are zero, while the "
                    + "space T has dimension 2nm."))))));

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

    private static Formula Kl(Formula first, Formula second) =>
        Seq(Mathcal, Grp(K), Underscore, Grp(n, Comma, m), Open, first, Comma, second, Close);

    private static Formula Plane => Seq(Integers, Caret, Grp(D(2)), Sp, To, Sp, Complexes);

    private static Formula Dop(Formula first, Formula second) => At(Sub(F.Id("D"), first), second);

    private static Formula Tht(Formula first, Formula second) => At(Sub(F.Lambda, n), first, second);

    private static Formula Ph(Formula first) => At(Sub(Varphi, first), Alpha);

    private static Formula Rt =>
        Seq(Sqrt, Grp(Op("cos"), Caret, Grp(D(2)), Sp, Theta, Sp, Plus, Sp, Op("cos"), Caret, Grp(D(2)), Sp,
            At(Sub(Varphi, k), Alpha)));
}
