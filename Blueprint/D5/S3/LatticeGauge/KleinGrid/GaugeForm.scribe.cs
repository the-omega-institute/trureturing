using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LatticeGauge.KleinGrid;

internal sealed class GaugeFormDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/LatticeGauge/KleinGrid/GaugeForm.";

    private static readonly Formula
        a = F.Id("a"), b = F.Id("b"), c = F.Id("c"), d = F.Id("d"), f = F.Id("f"), h = F.Id("h"),
        m = F.Id("m"), n = F.Id("n"), r = F.Id("r"), s = F.Id("s"), t = F.Id("t"), u = F.Id("u"),
        v = F.Id("v"), x = F.Id("x"), y = F.Id("y"), K = F.Id("K"), S = F.Id("S"), T = F.Id("T");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "On a Klein-bottle grid or a torus grid with an even number of vertices, multiplication by a "
          + "phase at every vertex turns the hopping operator of any weight with flux pi into one explicit "
          + "operator on functions with twisted periodicity.",
        H("The gauge form of hopping operators with flux pi"),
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
            Paragraph(Text("The torus grid is defined in the same way, with (u,v) identified with (u+n,v) and with "
                + "(u,v+m).")),
            Paragraph(Text("Two weights can look different and still give the same physics. If every value of a "
                + "function is multiplied by a phase that depends on the vertex, the operator takes the "
                + "same form with other weights. If n·m is even, the theorem below uses this freedom to "
                + "replace all weights with flux π by one simple choice of signs. The price is a factor in "
                + "the periodicity conditions of the functions.")),
            Definition("phase-group", "IsPhaseGroup", "Groups of phases",
                Rows(
                    Seq(Forall, Sp, S, Sp, Subseteq, Sp, Complexes, Comma, SemiSpace, Ph(S), Sp,
                        Leftrightarrow, Sp, Minus, D(1), Sp, InMacro, Sp, S, SemiSpace, Land, SemiSpace, Open,
                        Sp, Every(S, x, y), x, Sp, y, Sp, InMacro, Sp, S, Sp, Close),
                    Seq(Quad, Sp, Land, SemiSpace, Open, Sp, Every(S, x), x, Caret, Grp(Minus, D(1)), Sp,
                        InMacro, Sp, S, Sp, Close, SemiSpace, Land, SemiSpace, Open, Sp, Every(S, x), Abs(x),
                        Sp, Eq, Sp, D(1), Sp, Close)),
                Paragraph(Text("The largest example is the circle of all complex numbers of modulus one, and the "
                    + "smallest is the set of the two signs 1 and −1."))),
            Definition("gauge-transformation", "IsGauge", "Gauge transformations",
                Rows(
                    Seq(Forall, Sp, Mu, Comma, a, Comma, b, Comma, c, Comma, d, Sp, Colon, Sp, Plane, Comma,
                        SemiSpace, Fn("IsGauge", Mu, a, b, c, d), Sp, Leftrightarrow, Sp, Every(Integers, u,
                        v)),
                    Seq(Quad, Sp, At(c, u, v), Sp, Eq, Sp, At(Mu, u, v), Thin, At(a, u, v), Thin, Conj(At(Mu,
                        Seq(u, Plus, D(1)), v)), SemiSpace, Land, SemiSpace, At(d, u, v), Sp, Eq, Sp, At(Mu, u,
                        v), Thin, At(b, u, v), Thin, Conj(At(Mu, u, Seq(v, Plus, D(1)))))),
                Paragraph(Text("The pair (a,b) consists of the old weights and the pair (c,d) of the new ones. Each "
                    + "edge gets the phase of its start and the conjugate phase of its end."))),
            Paragraph(Text("The spaces in the theorem are defined by twisted periodicity. The space K(h,κ) consists "
                + "of the complex functions f on the integer points with f(u+n,v) = h f(u,v) and f(−u,v+m) "
                + "= κ f(u,v), and T(h,κ) of those with f(u+n,v) = h f(u,v) and f(u,v+m) = κ f(u,v). For h "
                + "= κ = 1 these are the functions on the two grids.")),
            Paragraph(Text("The reference weight takes the value 1 on the horizontal edges and (−1) to the power u "
                + "on the vertical edges starting at (u,v) if n is even. If n is odd, it takes the value "
                + "(−1) to the power v on the horizontal edges starting at (u,v) and 1 on the vertical "
                + "edges. It has flux π, and both holonomies are 1. This weight exists only for even n·m, "
                + "because no weight made of signs has flux π if n·m is odd.")),
            Theorem("grid-gauge-form", "grid_gauge_form", "Every flux-pi operator is a twisted reference operator",
                Rows(
                    Seq(Every(Naturals, n, m), n, m, Sp, F.Text, Grp(Sp, F.Id("even")), Sp, Rightarrow),
                    Seq(Quad, Sp, Open, Sp, Every(Fn("KleinFluxWeight", n, m), s), Exists, Sp, Mu, Sp, Colon,
                        Sp, Plane, Comma, SemiSpace, Exists, Sp, F.Phi, Sp, InMacro, Sp, Fn("Iso", Kl(Row(s),
                        Col(s)), Kl(D(1), D(1))), Comma),
                    Seq(Quad, Quad, Sp, Open, Sp, Every(Integers, u, v), Abs(At(Mu, u, v)), Sp, Eq, Sp, D(1),
                        Sp, Close),
                    Seq(Quad, Quad, Sp, Land, SemiSpace, Open, Sp, Every(Kl(Row(s), Col(s)), f),
                        Every(Integers, u, v), Open, F.Phi, Sp, f, Close, Open, u, Comma, v, Close, Sp, Eq, Sp,
                        At(Mu, u, v), Sp, At(f, u, v), Sp, Close),
                    Seq(Quad, Quad, Sp, Land, SemiSpace, Open, Sp, Every(Kl(Row(s), Col(s)), f), At(F.Id("D"),
                        s), Sp, Open, F.Phi, Sp, f, Close, Sp, Eq, Sp, F.Phi, Sp, Open, Sp, Dop(Seq(Row(s),
                        Comma, Col(s)), r), Sp, f, Sp, Close, Sp, Close, Sp, Close),
                    Seq(Quad, Sp, Land, SemiSpace, Open, Sp, Every(Fn("TorusFluxWeight", n, m), s), Exists, Sp,
                        Mu, Sp, Colon, Sp, Plane, Comma, SemiSpace, Exists, Sp, F.Phi, Sp, InMacro, Sp,
                        Fn("Iso", Tw(Row(s), Col(s)), Tw(D(1), D(1))), Comma),
                    Seq(Quad, Quad, Sp, Open, Sp, Every(Integers, u, v), Abs(At(Mu, u, v)), Sp, Eq, Sp, D(1),
                        Sp, Close),
                    Seq(Quad, Quad, Sp, Land, SemiSpace, Open, Sp, Every(Tw(Row(s), Col(s)), f),
                        Every(Integers, u, v), Open, F.Phi, Sp, f, Close, Open, u, Comma, v, Close, Sp, Eq, Sp,
                        At(Mu, u, v), Sp, At(f, u, v), Sp, Close),
                    Seq(Quad, Quad, Sp, Land, SemiSpace, Open, Sp, Every(Tw(Row(s), Col(s)), f), At(F.Id("D"),
                        s), Sp, Open, F.Phi, Sp, f, Close, Sp, Eq, Sp, F.Phi, Sp, Open, Sp, Dop(Seq(Row(s),
                        Comma, Col(s)), t), Sp, f, Sp, Close, Sp, Close, Sp, Close)),
                AssessedProvenance.FromRepo(),
                Paragraph(Text("Here r and t are the reference weights of the two grids, h(s) and κ(s) are the row "
                    + "and column holonomies of s, and Iso denotes the set of linear isomorphisms. The "
                    + "operator of s and the reference operator on twisted functions differ only by "
                    + "multiplication with phases, so they have the same spectrum, and the absolute values "
                    + "of their eigenfunctions agree.")),
                Paragraph(Text("The argument is the usual one for gauge fields. Two weights with flux π have a "
                    + "quotient with trivial product around every square, so on the plane grid they differ "
                    + "by a function μ of modulus one, normalised by μ(0,0) = 1. This function need not be "
                    + "invariant under the identifications. Its behaviour under the two identifications is "
                    + "exactly the twist by the holonomies."))))));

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

    private static Formula Row(Formula first) => Sub(h, first);

    private static Formula Col(Formula first) => Sub(Kappa, first);

    private static Formula Conj(Formula first) => Seq(Overline, Grp(first));

    private static Formula Abs(Formula first) => Seq(Lvert, Sp, first, Sp, Rvert);

    private static Formula Dop(Formula first, Formula second) => At(Sub(F.Id("D"), first), second);

    private static Formula Ph(Formula first) => Fn("IsPhaseGroup", first);
}
