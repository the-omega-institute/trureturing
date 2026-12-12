using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.NativeClock;

internal sealed class SharedPreparationReturnsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/NativeClock/SharedPreparationReturns";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/omegainstitute2026sharedpreparation");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Repeated returns on a shared hidden ray",
        H("Repeated returns on a shared hidden ray"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("agreement-gap"),
                DeclarationHandle.Create(Owner + ".agreement_gap"),
                H("The quadratic agreement difference"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For fresh gate histories on a shared uniform ray, the change in agreement is the difference of the two averages of the conditional agreement probabilities."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("agreement-gap-increases"),
                DeclarationHandle.Create(Owner + ".agreement_gap_increases"),
                H("Physical sign and monotonicity of the agreement difference"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The agreement difference increases strictly with sign correlation and is negative at every admissible correlation."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("minimax-experiment"),
                DeclarationHandle.Create(Owner + ".minimax_experiment"),
                H("Finite minimax decision with two return bits"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Guess depth two when the bits differ. Its worst-case success occurs at correlation one, where the same rule is the unique maximizer among all randomized decisions."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mean-at-cancellation"),
                DeclarationHandle.Create(Owner + ".mean_at_cancellation"),
                H("Equal single-return means"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The two return rates each average to one quarter over the uniform ray at the cancellation correlation."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("single-return-minimax"),
                DeclarationHandle.Create(Owner + ".single_return_minimax"),
                H("Minimax decision from one return"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Depth guessing from one anonymous return guarantees success one half. Every randomized decoder has that success at the cancellation correlation."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("shared-pair-second-moment"),
                DeclarationHandle.Create(Owner + ".shared_pair_second_moment"),
                H("The difference of the shared-ray second moments"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The exact negative second-moment difference gives the change in the probability that both reports return at the cancellation correlation."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("redraw-equal-at-cancellation"),
                DeclarationHandle.Create(Owner + ".redraw_equal_at_cancellation"),
                H("Independent redraw gives the same finite law"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("At the cancellation correlation every finite string of reports has the same probability at both depths when each trial independently redraws the preparation."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("separation-is-minimum"),
                DeclarationHandle.Create(Owner + ".separation_is_minimum"),
                H("The minimum cross-depth conditional separation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The two finite sets of conditional return rates at cancellation have a strictly positive minimum separation, attained on the third coordinate ray at both depths."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("physical-rates"),
                DeclarationHandle.Create(Owner + ".physical_rates"),
                H("The conditional rates lie in the unit interval"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The rational table gives valid one-step rates and two-step endpoint rates. Affine dependence gives valid rates throughout the admissible correlation interval."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("repeated-error-le"),
                DeclarationHandle.Create(Owner + ".repeated_error_le"),
                H("Uniform conditional error with repeated preparations"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Comparing the empirical return fraction with both finite rate sets identifies the depth with conditional error at most one over the sample count times the squared separation, for every ray."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("repeated-error-tends-to-zero"),
                DeclarationHandle.Create(Owner + ".repeated_error_tends_to_zero"),
                H("The repeated-test error tends to zero"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("At either depth and any fixed shared ray, the error probability of nearest-rate classification tends to zero as the number of conditionally independent preparations grows."))),
                DescribeRole.Theorem))));
}
