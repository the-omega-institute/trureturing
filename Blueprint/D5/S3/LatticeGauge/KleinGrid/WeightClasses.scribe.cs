using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LatticeGauge.KleinGrid;

internal sealed class WeightClassesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/LatticeGauge/KleinGrid/WeightClasses.";

    private static readonly Formula
        a = F.Id("a"), b = F.Id("b"), e = F.Id("e"), h = F.Id("h"), m = F.Id("m"), n = F.Id("n"),
        s = F.Id("s"), t = F.Id("t"), u = F.Id("u"), v = F.Id("v"), B = F.Id("B"), C = F.Id("C"),
        K = F.Id("K"), S = F.Id("S"), T = F.Id("T");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Up to gauge transformations a weight with flux pi on a Klein-bottle or torus grid is "
          + "determined by its two holonomies, and when the number of vertices is even there are exactly "
          + "four real classes on each grid.",
        H("Gauge classes of flux-pi weights"),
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
            Paragraph(Text("A gauge transformation multiplies functions by a phase μ(p) at every vertex p and "
                + "changes the weights accordingly: the weight of an edge from p to q is multiplied by μ(p) "
                + "and by the conjugate of μ(q). It does not change the products of weights along closed "
                + "walks. The theorems below say that for flux π these products are complete invariants, "
                + "and they determine which values occur.")),
            Paragraph(Text("The weights and the phases are taken from a set S of complex numbers of modulus one that "
                + "contains −1 and is closed under products and inverses. This condition is written "
                + "IsPhaseGroup(S). The largest example is the circle of all complex numbers of modulus "
                + "one, and the smallest is the set of the two signs 1 and −1.")),
            Definition("klein-gauge-classes", "kleinSetoid", "Gauge classes on the Klein-bottle grid",
                Rows(
                    Seq(Forall, Sp, S, Sp, Subseteq, Sp, Complexes, Comma, SemiSpace, Ph(S), Sp, Rightarrow,
                        Sp, Every(Naturals, n, m), Every(Seq(Fn("KleinFluxWeight", n, m), Sp, F.Text, Grp(Sp,
                        F.Id("with"), Sp, F.Id("values"), Sp, F.Id("in"), Sp), Sp, S), s, t)),
                    Seq(Quad, Sp, s, Sp, Sim, Underscore, Grp(S), Sp, t, Sp, Leftrightarrow, Sp, Exist(Kl(D(1),
                        D(1)), Mu), Open, Sp, Every(Integers, u, v), At(Mu, u, v), Sp, InMacro, Sp, S, Sp,
                        Close),
                    Seq(Quad, Quad, Sp, Land, SemiSpace, Fn("IsGauge", Mu, Sub(a, s), Sub(b, s), Sub(a, t),
                        Sub(b, t)))),
                Paragraph(Text("The last condition says that the weights change as described above, so a(t) at (u,v) "
                    + "is the product of μ(u,v), of a(s) at (u,v) and of the conjugate of μ(u+1,v), and "
                    + "similarly for b. The condition on μ says that it is a function on the vertices of "
                    + "the Klein-bottle grid. The set of equivalence classes is written C(S) in the "
                    + "theorems below."))),
            Definition("torus-gauge-classes", "torusSetoid", "Gauge classes on the torus grid",
                Rows(
                    Seq(Forall, Sp, S, Sp, Subseteq, Sp, Complexes, Comma, SemiSpace, Ph(S), Sp, Rightarrow,
                        Sp, Every(Naturals, n, m), Every(Seq(Fn("TorusFluxWeight", n, m), Sp, F.Text, Grp(Sp,
                        F.Id("with"), Sp, F.Id("values"), Sp, F.Id("in"), Sp), Sp, S), s, t)),
                    Seq(Quad, Sp, s, Sp, Sim, Underscore, Grp(S), Sp, t, Sp, Leftrightarrow, Sp, Exist(Tw(D(1),
                        D(1)), Mu), Open, Sp, Every(Integers, u, v), At(Mu, u, v), Sp, InMacro, Sp, S, Sp,
                        Close),
                    Seq(Quad, Quad, Sp, Land, SemiSpace, Fn("IsGauge", Mu, Sub(a, s), Sub(b, s), Sub(a, t),
                        Sub(b, t)))),
                Paragraph(Text("The set of equivalence classes is written B(S) in the theorems below."))),
            Theorem("klein-gauge-classification", "klein_classes", "Classification on the Klein-bottle grid",
                Rows(
                    Seq(Forall, Sp, S, Sp, Subseteq, Sp, Complexes, Comma, SemiSpace, Ph(S), Sp, Rightarrow,
                        Sp, Every(Naturals, n, m), D(1), Sp, Leq, Sp, n, Sp, Rightarrow, Sp, D(1), Sp, Leq, Sp,
                        m, Sp, Rightarrow),
                    Seq(Quad, Sp, Open, Sp, Every(Fn("KleinFluxWeight", n, m), s), Every(Integers, v),
                        Fn("rowHol", n, Sub(a, s), v), Sp, Eq, Sp, Open, Minus, D(1), Close, Caret, Grp(n, v),
                        Sp, At(h, s), Sp, Close),
                    Seq(Quad, Sp, Land, SemiSpace, Open, Sp, Exists, Sp, e, Sp, InMacro, Sp, Fn("Bij", CK(S),
                        Seq(OpenBrace, Sp, h, Sp, InMacro, Sp, S, Sp, Mid, Sp, h, Caret, Grp(D(2)), Sp, Eq, Sp,
                        Open, Minus, D(1), Close, Caret, Grp(n, m), Sp, CloseBrace, Sp, Times, Sp, S)), Comma),
                    Seq(Quad, Quad, Sp, Every(Seq(Fn("KleinFluxWeight", n, m), Sp, F.Text, Grp(Sp,
                        F.Id("with"), Sp, F.Id("values"), Sp, F.Id("in"), Sp), Sp, S), s), At(e,
                        Seq(OpenBracket, s, CloseBracket)), Sp, Eq, Sp, Open, At(h, s), Comma, Sp, At(Kappa,
                        s), Close, Sp, Close)),
                AssessedProvenance.FromRepo(),
                Paragraph(Text("Here Bij(X,Y) is the set of bijections from X to Y. The row holonomy changes by the "
                    + "factor (−1) to the power n from one row to the next, because the n squares between "
                    + "the two rows contribute n factors −1. The gluing map reverses the row v = 0 and "
                    + "carries it to the row v = m. So the conjugate of h(s) equals (−1) to the power nm "
                    + "times h(s), which gives the condition on h.")),
                Paragraph(Text("Conversely, two weights with equal holonomies differ by a gauge function on the "
                    + "plane grid that respects both identifications, so they lie in one class. Every "
                    + "admissible pair occurs. To get it for even nm, change the reference weight, which "
                    + "has the holonomies 1 and 1, by a function μ of modulus one on the plane grid that "
                    + "picks up the factors h and κ under the two identifications. For odd nm the number h "
                    + "is one of the two imaginary units, and the same construction starts from another "
                    + "weight."))),
            Theorem("torus-gauge-classification", "torus_classes", "Classification on the torus grid",
                Rows(
                    Seq(Forall, Sp, S, Sp, Subseteq, Sp, Complexes, Comma, SemiSpace, Ph(S), Sp, Rightarrow,
                        Sp, Every(Naturals, n, m), D(1), Sp, Leq, Sp, n, Sp, Rightarrow, Sp, D(1), Sp, Leq, Sp,
                        m, Sp, Rightarrow),
                    Seq(Quad, Sp, Open, Sp, n, m, Sp, F.Text, Grp(Sp, F.Id("odd")), Sp, Rightarrow, Sp,
                        Fn("TorusFluxWeight", n, m), Sp, Eq, Sp, Emptyset, Sp, Close),
                    Seq(Quad, Sp, Land, SemiSpace, Open, Sp, Every(Fn("TorusFluxWeight", n, m), s),
                        Every(Integers, v), Fn("rowHol", n, Sub(a, s), v), Sp, Eq, Sp, Open, Minus, D(1),
                        Close, Caret, Grp(n, v), Sp, At(h, s), Sp, Close),
                    Seq(Quad, Sp, Land, SemiSpace, Open, Sp, n, m, Sp, F.Text, Grp(Sp, F.Id("even")), Sp,
                        Rightarrow, Sp, Exist(Fn("Bij", CT(S), Seq(S, Sp, Times, Sp, S)), e)),
                    Seq(Quad, Quad, Sp, Every(Seq(Fn("TorusFluxWeight", n, m), Sp, F.Text, Grp(Sp,
                        F.Id("with"), Sp, F.Id("values"), Sp, F.Id("in"), Sp), Sp, S), s), At(e,
                        Seq(OpenBracket, s, CloseBracket)), Sp, Eq, Sp, Open, At(h, s), Comma, Sp, At(Kappa,
                        s), Close, Sp, Close)),
                AssessedProvenance.FromRepo(),
                Paragraph(Text("On the torus the product over all squares is one, because every edge belongs to two "
                    + "squares with opposite directions. With flux π this product is (−1) to the power nm, "
                    + "so nm must be even. Then both holonomies are free."))),
            Theorem("number-of-real-gauge-classes", "card_real_classes", "Four real classes",
                Rows(
                    Seq(Every(Naturals, n, m), D(1), Sp, Leq, Sp, n, Sp, Rightarrow, Sp, D(1), Sp, Leq, Sp, m,
                        Sp, Rightarrow),
                    Seq(Quad, Sp, Abs(CK(Seq(OpenBrace, D(1), Comma, Minus, D(1), CloseBrace))), Sp, Eq, Sp,
                        Begin, Grp(F.Id("cases")), Sp, D(4), Comma, Sp, Amp, Sp, n, m, Sp, F.Text, Grp(Sp,
                        F.Id("even")), Sp, RowBreak, Sp, D(0), Comma, Sp, Amp, Sp, n, m, Sp, F.Text, Grp(Sp,
                        F.Id("odd")), Sp, End, Grp(F.Id("cases")), SemiSpace, Land, SemiSpace,
                        Abs(CT(Seq(OpenBrace, D(1), Comma, Minus, D(1), CloseBrace))), Sp, Eq, Sp, Begin,
                        Grp(F.Id("cases")), Sp, D(4), Comma, Sp, Amp, Sp, n, m, Sp, F.Text, Grp(Sp,
                        F.Id("even")), Sp, RowBreak, Sp, D(0), Comma, Sp, Amp, Sp, n, m, Sp, F.Text, Grp(Sp,
                        F.Id("odd")), Sp, End, Grp(F.Id("cases")))),
                AssessedProvenance.FromRepo(),
                Paragraph(Text("The weights are now signs and the gauge functions take the values 1 and −1. For even "
                    + "nm the four classes are given by the signs of h and κ. For odd nm the condition that "
                    + "the square of h is −1 has no real solution on the Klein-bottle grid."))))));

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

    private static Formula Complexes => Seq(Mathbb, Grp(F.Id("C")));

    private static Formula Kl(Formula first, Formula second) =>
        Seq(Mathcal, Grp(K), Underscore, Grp(n, Comma, m), Open, first, Comma, second, Close);

    private static Formula Tw(Formula first, Formula second) =>
        Seq(Mathcal, Grp(T), Underscore, Grp(n, Comma, m), Open, first, Comma, second, Close);

    private static Formula Abs(Formula first) => Seq(Lvert, Sp, first, Sp, Rvert);

    private static Formula Ph(Formula first) => Fn("IsPhaseGroup", first);

    private static Formula CK(Formula first) =>
        Seq(Mathcal, Grp(C), Underscore, Grp(first), Open, n, Comma, m, Close);

    private static Formula CT(Formula first) =>
        Seq(Mathcal, Grp(B), Underscore, Grp(first), Open, n, Comma, m, Close);
}
