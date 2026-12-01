using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.Algebraic.SvininPowerSums;

internal sealed class SvininPowerSumsOriginalDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Recurrence/Algebraic/SvininPowerSums/Original.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RecurrenceComposition/svinin2018conjectures");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Svinin’s original coefficient-defined odd-power identity holds for all positive n and j and natural k.",
        H("Svinin’s Conjecture 3.1"),
        Blocks(
            Node("sourceC", "Coefficient in Equation (2.1)",
                "For natural n, r and q, take the coefficient of X^(r+q) in (X + ⋯ + Xⁿ)^r. The polynomial expansion "
                + "uses the range 0 ≤ q ≤ r(n − 1).", fromLiterature: true),
            Node("sourceLittleS", "Odd moment of the coefficients",
                "For natural n, r and k, weight the source coefficients in that range by the integer powers (r + "
                + "q)^(2k+1). This is the paper’s s_{k,r}(n).", fromLiterature: true),
            Node("sourceTildeS", "Shifted weak tuple sum",
                "For natural n, j and k, sum (λᵢ − in)^(2k+1) in the integers over weakly increasing j-tuples in [1,jn] "
                + "and zero-based i in Fin j.", fromLiterature: true),
            Node("sourceS", "Binomial coefficient sum",
                "For natural n, j and k, sum choose(j(n + 1),q) times sourceLittleS(n,j − q,k) in the integers for 0 ≤ q "
                + "< j.", fromLiterature: true),
            Node("conjecture_3_1", "Original odd-power identity for every tuple length",
                "The equality is Conjecture 3.1, Equation (3.2), in arXiv:1610.05387v2. The signed Laurent identity "
                + "compares the polynomials for weak tuples and ordered powers. The additive moment sends each monomial of "
                + "exponent t to t^(2k+1) and negates under inversion. Both antisymmetric expressions therefore evaluate "
                + "to twice the corresponding source sum. Cancelling two in the integers gives the claimed equality, "
                + "including k = 0. The source establishes lengths one and two. Historical priority for the full identity "
                + "in the single-author 2019 follow-up remains unresolved.", DescribeRole.Theorem, statement: StatementSource.FromAuthor(Result())))));

    private static DocumentBlock Node(string declaration, string title, string prose,
        DescribeRole role = DescribeRole.Definition, bool fromLiterature = false, StatementSource? statement = null) =>
        Describe.Lean(DescribeId.Create("svinin-power-sums-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + declaration), H(title), statement ?? StatementSource.WithoutFormula(),
            fromLiterature ? AssessedProvenance.FromLiterature(Source) : AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role);

    private static Formula Result()
    {
        var n = F.Id("n");
        var j = F.Id("j");
        var k = F.Id("k");
        Formula Positive(Formula x) => new Formula.Relation(D(1), FormulaRelationOperator.LessThanOrEqual, x);
        Formula All(string name, Formula body) =>
            new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), Seq(Mathbb, Grp(F.Id("N"))), body);
        var equation = Equal(Call("sourceTildeS", n, j, k), Call("sourceS", n, j, k));
        var body = Seq(Positive(n), Sp, Implies, Sp, Positive(j), Sp, Implies, Sp, equation);
        return Disp(All("n", All("j", All("k", body))));
    }
}
