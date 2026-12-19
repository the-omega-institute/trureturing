using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.PluckingPolynomial;

internal sealed class IbarraStarUnimodalityDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/PluckingPolynomial/IbarraStarUnimodality.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/ibarra2023plucking");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The coefficients of the delayed plucking polynomial of every finite plane star with delays 1 or 2 are unimodal.",
        H("Unimodality of the delayed plucking polynomial of a plane star"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("ibarra-star-plucking"),
                DeclarationHandle.Create(Owner + "starPlucking"),
                H("The delayed plucking polynomial of a star"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "Number the n rays of a plane star from right to left, starting at zero. "
                        + "Give each ray a natural-number delay. The root-only star has polynomial 1. "
                        + "For a nonempty star, sum over the rays whose delay is 1. "
                        + "Ray i contributes q to the power i times the polynomial after removing that ray. "
                        + "Each surviving ray stays in its induced order and its delay d becomes max(1, d − 1). "
                        + "An empty eligible set gives the zero polynomial.")),
                    Paragraph(Text(
                        "This is the displayed recursion in Definition 1.7. Example 1.8 permits a pluck whenever "
                        + "a delay-one leaf is present, including when other leaves have larger delays."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ibarra-star-coefficient-unimodality"),
                DeclarationHandle.Create(Owner + "starPlucking_coeff_unimodal"),
                H("Conjecture 4.1 for every ordered star"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "For every natural number n and every assignment of delays in {1, 2} to the n rays, "
                        + "there exists a natural coefficient index m. For all natural indices i ≤ j ≤ m "
                        + "the coefficient at i is at most that at j. For all m ≤ i ≤ j the coefficient at j "
                        + "is at most that at i. This includes the root-only star, either singleton delay, "
                        + "and the zero polynomial. The assignment may have any order.")),
                    Paragraph(Text(
                        "For a nonempty star, the first pluck resets all surviving delays to 1. "
                        + "Summing over the first pluck yields the eligibility polynomial times the "
                        + "q-factorial of n − 1, as in Proposition 2.5.")),
                    Paragraph(Text(
                        "For n ≥ 2, convolve first with the interval of length n − 1. The eligibility "
                        + "coefficients are nonnegative and supported at indices 0 through n − 1. "
                        + "The successive differences are nonnegative before the central step and "
                        + "nonpositive after it. Either sign at that step allows a peak. For any "
                        + "unimodal sequence, the difference across a uniform window of length r is "
                        + "the entering coefficient minus the coefficient r positions earlier. "
                        + "As the window crosses the peak this difference is nonincreasing, so each "
                        + "remaining q-integer factor preserves unimodality."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("ibarra-2023-star-plucking-unimodality"),
                    ResolutionKind.Proved))), []));
}
