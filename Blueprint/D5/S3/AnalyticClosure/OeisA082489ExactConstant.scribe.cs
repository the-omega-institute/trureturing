using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.AnalyticClosure;

internal sealed class OeisA082489ExactConstantDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/AnalyticClosure/OeisA082489ExactConstant.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Asymptotics/phuc2026a082489");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact positive leading constant of the five-factor binomial sum OEIS A082489.",
        H("The OEIS A082489 leading constant"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("a082489-sequence"),
                DeclarationHandle.Create(Prefix + "a"),
                H("Five binomial factors"),
                StatementSource.FromAuthor(Disp(SequenceFormula())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "The sum includes both endpoints for every natural n, including n = 0. "
                    + "The five upper arguments are n, n+k, n+2k, n+3k, and n+4k."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("a082489-growth-polynomial"),
                DeclarationHandle.Create(Prefix + "growthPolynomial"),
                H("Growth polynomial"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("P(d) = (d - 1)^5 - 3125 d^4."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("a082489-constant-polynomial"),
                DeclarationHandle.Create(Prefix + "constantPolynomial"),
                H("Polynomial under the square root"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Q(d) = -72 d^4 + 225344 d^3 + 49360 d^2 + 561 d - 193."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("a082489-quoted-constant"),
                DeclarationHandle.Create(Prefix + "quotedConstant"),
                H("Leading constant"),
                StatementSource.FromAuthor(Disp(Seq(
                    Call("C", F.Id("d")), Eq, new Formula.Fraction(Seq(Sqrt, Grp(
                        new Formula.Fraction(Call("Q", F.Id("d")), new Formula.Power(Pi, D(4))))),
                        D(1, 0, 0))))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The square root is the nonnegative real square root."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("a082489-exact-limit"),
                DeclarationHandle.Create(Prefix + "result"),
                H("Unique growth root and exact full limit"),
                StatementSource.FromAuthor(Disp(ResultFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "There is exactly one real d > 1 with P(d) = 0. For every such d, "
                        + "C(d) is strictly positive and the displayed limit holds through the "
                        + "natural numbers. The sum is natural-valued and cast to the reals "
                        + "before multiplication and division in the limit.")),
                    Paragraph(Text(
                        "Set x = (d-1)/(d+4) and u_j = 1+jx. The binomial masses use "
                        + "sample sizes n+jk and probabilities x/u_j. The five probability "
                        + "weights telescope to d raised to -n. In the central window "
                        + "|k-nx| <= n^(7/12), each mass has a uniform relative Gaussian "
                        + "estimate and the variance and exponent corrections tend to zero. "
                        + "Outside that window the first mass bounds the product. The "
                        + "Gaussian lattice sum gives the leading constant, and the "
                        + "growth equation identifies its positive square root branch."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("oeis-a082489-exact-constant"), ResolutionKind.Proved)))));

    private static Formula SequenceFormula()
    {
        Formula n = F.Id("n");
        Formula k = F.Id("k");
        Formula j = F.Id("j");
        return Seq(Call("a", n), Eq,
            Sum, Underscore, Grp(k, Eq, D(0)), Caret, Grp(n),
            Prod, Underscore, Grp(j, Eq, D(0)), Caret, Grp(D(4)),
            Call("choose", Seq(n, Plus, j, k), k));
    }

    private static Formula ResultFormula()
    {
        Formula d = F.Id("d");
        Formula n = F.Id("n");
        Formula root = Seq(D(1), Lt, d, Land, Call("P", d), Eq, D(0));
        Formula real = Seq(Mathbb, Grp(F.Id("R")));
        Formula index = Seq(n, To, Infty, Comma, n, InMacro, Mathbb, Grp(F.Id("N")));
        Formula normalized = new Formula.Fraction(
            Seq(new Formula.Power(n, D(2)), Call("a", n)), new Formula.Power(d, n));
        return Seq(
            Open, Exists, Bang, d, InMacro, real, Comma, root, Close,
            Land,
            Open, Forall, d, InMacro, real, Comma, Open, root, Close, Implies,
            Open, D(0), Lt, Call("C", d), Land,
            Lim, Underscore, Grp(index), normalized, Eq, Call("C", d), Close, Close);
    }

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
}
