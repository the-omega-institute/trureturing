using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.CayleyDicksonNullity;

internal sealed class InvolutionBlocksDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Algebra/CayleyDicksonNullity/InvolutionBlocks.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The dimension of the solution space of a linear system that couples coordinates in pairs.",
        H("Linear systems coupled along an involution"),
        Blocks(
            Paragraph(
                Text("Consider finitely many unknowns arranged in pairs, and one equation for each unknown "
                    + "that involves only this unknown and its partner. Each pair gives a system of two "
                    + "equations in two unknowns. It has only the zero solution when its determinant is "
                    + "nonzero, a line of solutions when the determinant vanishes and some coefficient does "
                    + "not, and a plane of solutions when all four coefficients vanish. The theorem states "
                    + "the resulting dimension without choosing representatives of the pairs.")),
            Theorem("two_mul_finrank_eq_card", "Dimension of the solution space", TwoMulFinrankEqCardFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Here "),
                    M(F.Id("S")),
                    Text(" is a finite set, "),
                    M(F.Id("F")),
                    Text(" is a field and "),
                    M(F.Id("V")),
                    Text(" is a vector space over "),
                    M(F.Id("F")),
                    Text(" with coordinates indexed by "),
                    M(F.Id("S")),
                    Text(" through "),
                    M(Varphi),
                    Text(". The condition "),
                    M(
                        F.Id("A"), Underscore, Grp(F.Id("k")), Sp, F.Id("A"), Underscore, Grp(Tau, Open, F.Id("k"),
                        Close), Sp, Eq, Sp, F.Id("B"), Underscore, Grp(F.Id("k")), Sp, F.Id("B"), Underscore, Grp(Tau,
                        Open, F.Id("k"), Close)),
                    Text(" is the vanishing of the determinant for the pair of "),
                    M(F.Id("k")),
                    Text(". Both conditions are symmetric in "),
                    M(F.Id("k")),
                    Text(" and "),
                    M(Tau, Open, F.Id("k"), Close),
                    Text(", so each set on the right is a union of pairs. A pair whose four coefficients "
                        + "vanish belongs to both sets. If every "),
                    M(F.Id("A"), Underscore, Grp(F.Id("k"))),
                    Text(" is nonzero, the second set is empty.")),
                Paragraph(
                    Text("The map "),
                    M(Tau),
                    Text(" must not have fixed points. For one index "),
                    M(F.Id("k")),
                    Text(" with "),
                    M(Tau, Open, F.Id("k"), Close, Sp, Eq, Sp, F.Id("k")),
                    Text(" and "),
                    M(
                        F.Id("A"), Underscore, Grp(F.Id("k")), Sp, Eq, Sp, F.Id("B"), Underscore, Grp(F.Id("k")), Sp,
                        Eq, Sp, D(1)),
                    Text(" over the rational numbers, the equation is "),
                    M(D(2), Sp, F.Id("x"), Sp, Eq, Sp, D(0)),
                    Text(". The left side is "),
                    M(D(0)),
                    Text(" and the right side is "),
                    M(D(1)),
                    Text(".")),
                Paragraph(
                    Text("Restricting a solution to the two coordinates of every pair identifies "),
                    M(F.Id("K")),
                    Text(" with the product of the solution spaces of the pairs. A pair contributes "),
                    M(D(0)),
                    Text(", "),
                    M(D(1)),
                    Text(" or "),
                    M(D(2)),
                    Text(" to the dimension in the three cases above. Each pair has two members in "),
                    M(F.Id("S")),
                    Text(", which gives the factor "),
                    M(D(2)),
                    Text(" on the left."))))));

    private static DocumentBlock Theorem(
        string name, string title, Formula formula, AssessedProvenance provenance, params DocumentBlock[] text) =>
        Describe.Lean(DescribeId.Create(Slug(name)), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(Disp(formula)), provenance, Blocks(text), DescribeRole.Theorem);

    private static Inline M(params Formula[] items) => Math(In(Seq(items)));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static string Slug(string name) => "cd-involution-blocks-" + name.Replace('_', '-').ToLowerInvariant();

    private static Formula TwoMulFinrankEqCardFormula() => Seq(
            Forall, Sp, Varphi, Sp, Colon, Sp, F.Id("V"), Sp, To, Sp, F.Id("F"), Caret, Grp(F.Id("S")), Sp,
            Op("linear"), Sp, Op("and"), Sp, Op("bijective"), Comma, Sp, Quad, Sp, Forall, Sp, Tau, Sp, Colon, Sp,
            F.Id("S"), Sp, To, Sp, F.Id("S"), Comma, Sp, Quad, Sp, Forall, Sp, F.Id("A"), Comma, Sp, F.Id("B"), Sp,
            Colon, Sp, F.Id("S"), Sp, To, Sp, F.Id("F"), Comma, Sp, Quad, Sp, Forall, Sp, F.Id("K"), Sp, Subseteq, Sp,
            F.Id("V"), Sp, Op("subspace"), Comma, Sp, Quad, Sp, Open, Forall, Sp, F.Id("k"), Comma, Sp, Quad, Sp, Tau,
            Open, Tau, Open, F.Id("k"), Close, Close, Sp, Eq, Sp, F.Id("k"), Close, Sp, Land, Sp, Open, Forall, Sp,
            F.Id("k"), Comma, Sp, Quad, Sp, Tau, Open, F.Id("k"), Close, Sp, Neq, Sp, F.Id("k"), Close, Sp, Land, Sp,
            Open, Forall, Sp, F.Id("x"), Sp, InMacro, Sp, F.Id("V"), Comma, Sp, Quad, Sp, F.Id("x"), Sp, InMacro, Sp,
            F.Id("K"), Sp, Iff, Sp, Forall, Sp, F.Id("k"), Comma, Sp, Quad, Sp, F.Id("A"), Underscore, Grp(F.Id("k")),
            Sp, Varphi, Open, F.Id("x"), Close, Underscore, Grp(F.Id("k")), Sp, Plus, Sp, F.Id("B"), Underscore,
            Grp(F.Id("k")), Sp, Varphi, Open, F.Id("x"), Close, Underscore, Grp(Tau, Open, F.Id("k"), Close), Sp, Eq,
            Sp, D(0), Close, Sp, Implies, Sp, D(2), Sp, Op("dim"), Sp, F.Id("K"), Sp, Eq, Sp, Lvert, Sp, OpenBrace,
            Sp, F.Id("k"), Sp, InMacro, Sp, F.Id("S"), Sp, Mid, Sp, F.Id("A"), Underscore, Grp(F.Id("k")), Sp,
            F.Id("A"), Underscore, Grp(Tau, Open, F.Id("k"), Close), Sp, Eq, Sp, F.Id("B"), Underscore,
            Grp(F.Id("k")), Sp, F.Id("B"), Underscore, Grp(Tau, Open, F.Id("k"), Close), Sp, CloseBrace, Sp, Rvert,
            Sp, Plus, Sp, Lvert, Sp, OpenBrace, Sp, F.Id("k"), Sp, InMacro, Sp, F.Id("S"), Sp, Mid, Sp, F.Id("A"),
            Underscore, Grp(F.Id("k")), Sp, Eq, Sp, F.Id("B"), Underscore, Grp(F.Id("k")), Sp, Eq, Sp, F.Id("A"),
            Underscore, Grp(Tau, Open, F.Id("k"), Close), Sp, Eq, Sp, F.Id("B"), Underscore, Grp(Tau, Open, F.Id("k"),
            Close), Sp, Eq, Sp, D(0), Sp, CloseBrace, Sp, Rvert);
}
