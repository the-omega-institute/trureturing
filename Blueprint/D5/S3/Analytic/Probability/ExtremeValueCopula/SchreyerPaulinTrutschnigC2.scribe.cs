using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Probability.ExtremeValueCopula;

internal sealed class SchreyerPaulinTrutschnigC2Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/Probability/ExtremeValueCopula/SchreyerPaulinTrutschnigC2";
    private static Formula Real => Seq(Mathbb, Grp(F.Id("R")));
    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A six-clock extreme-value copula refutes the upper bound in conjecture C2.", H("The upper inequality in conjecture C2 fails"), Blocks(
            Describe.Lean(DescribeId.Create("claim"),
                DeclarationHandle.Create(Module + ".claim"),
                H("The conjectured upper bound"), StatementSource.FromAuthor(Disp(Seq(F.Id("claim"), Iff, Sp, Open, Forall, Sp,
                    F.Id("mu"), Colon, Sp, Call("Measure", Seq(Real, Times, Real)), Comma, Sp,
                    Call("IsMaxStableCopulaLaw", F.Id("mu")), Implies, Sp,
                    Call("spearmanRho", F.Id("mu")), Leq, Sp,
                    Call("c2Ceiling", Call("kendallTau", F.Id("mu"))), Close))),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Analysis/schreyer2017exactregion")),
                Blocks(Paragraph(Text("The assertion is universal over bivariate probability measures with uniform marginal pushforwards and positive-exponent max stability. The ceiling is the upper function in Section 6 of the cited paper."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("result"),
                DeclarationHandle.Create(Module + ".result"),
                H("A six-clock counterexample"), StatementSource.FromAuthor(Disp(Seq(Neg, Sp, F.Id("claim")))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The single law gives Kendall tau 334/9065 and Spearman rho 2143595/38780379. The exact gap over three halves of tau is 2718796/351544135635. The conjectured ceiling is smaller still."))), DescribeRole.Theorem, openProblemResolutionClaim: new OpenProblemResolutionClaim(ProblemSlugRef.Create("schreyer-paulin-trutschnig-c2"), ResolutionKind.Refuted)))));
}
