using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.QiGuoMatrixParameters;

internal sealed class ResultDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Analytic/QiGuoMatrixParameters/Result.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Analysis/qiguo2021exponentialmatrix");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact parameter region in the Qi–Guo exponential matrix inequality.",
        H("Qi–Guo’s exponential matrix inequality"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("summand"), DeclarationHandle.Create(Owner + "summand"),
                H("Exponential summand"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For positive u and x, the summand is u^α / (exp(x/u) − 1)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("parameter-range"), DeclarationHandle.Create(Owner + "result"),
                H("Exact range of α and ρ"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "The sum over row totals plus the sum over column totals bounds ρ times the sum over entries for every positive rectangular size, every entrywise positive real matrix, and every x > 0 exactly when ρ ≤ 0 or both 0 ≤ α and ρ ≤ 2.")),
                    Paragraph(Text(
                        "Positivity covers ρ ≤ 0. For α ≥ 0, exponential secant slopes imply that the summand per unit mass is nondecreasing. Applying that bound once to each row and once to each column gives the factor 2.")),
                    Paragraph(Text(
                        "For α < 0 and ρ > 0, all-ones N × N squares at x = 1 have a ratio bounded by 2(exp(1) − 1)N^α, which tends to zero. A singleton excludes ρ > 2 for α > 0. For α = 0 and ρ > 2, the all-ones 2 × 2 matrix at x = 2 log(ρ/2) has ratio 1 + ρ/2 < ρ."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("qi-guo-2021-exponential-matrix-parameters"),
                    ResolutionKind.Proved))),
        []));
}
