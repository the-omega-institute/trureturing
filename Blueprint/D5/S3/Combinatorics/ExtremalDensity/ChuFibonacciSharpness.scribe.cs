using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.ExtremalDensity;

internal sealed class ChuFibonacciSharpnessDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/ExtremalDensity/ChuFibonacciSharpness.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Estimation/chu2026mstd");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The asymptotic non-Fibonacci fraction exceeds Chu's proposed sharpness threshold.",
        H("Fibonacci discrepancy in sum-dominant sets"),
        Blocks(
            Describe.Lean(DescribeId.Create("chu-sharpness-claim"), DeclarationHandle.Create(Prefix + "claim"),
                H("The sharpness equality in Question 3.3"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("claim"), Sp, Eq, Sp, Open, F.Id("beta"),
                    Sp, Eq, Sp, D(1), Sp, Minus, Sp, F.Id("alpha0"), Close))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The set F contains zero and each positive Fibonacci value once. "
                    + "The quantity β(F) is the infimum of liminf |Aₙ ∖ F|/|Aₙ| over all sequences of nonempty "
                    + "finite integer sets with |Aₙ+Aₙ| > |Aₙ−Aₙ| at each n and |Aₙ| tending to infinity. "
                    + "The number α₀ is the unique root in (0,1) of α₀²(2−α₀)=1/2."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("chu-sharpness-result"), DeclarationHandle.Create(Prefix + "result"),
                H("Refutation of the sharpness equality"),
                StatementSource.FromAuthor(Disp(Seq(Neg, Sp, F.Id("claim")))), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Second-order inclusion–exclusion retains the full singleton total "
                    + "and subtracts the unordered overlap total. Uniform finite error bounds imply that "
                    + "every admissible sequence has limit inferior at least √2−1. The positive-Fibonacci "
                    + "count differs from the count in F by at most one because of zero. Base-29 digit "
                    + "products of Chu's eight-element example witness a nonempty infimum domain. "
                    + "Since 1−α₀ < √2−1, this refutes the proposed equality. "
                    + "The value of β(F) and Question 3.4 are outside this resolution."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("chu-2026-fibonacci-discrepancy-sharpness"), ResolutionKind.Refuted)))));
}
