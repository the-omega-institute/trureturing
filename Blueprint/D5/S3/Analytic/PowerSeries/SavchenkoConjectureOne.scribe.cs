using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.PowerSeries;

internal sealed class SavchenkoConjectureOneDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/PowerSeries/SavchenkoConjectureOne.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Analysis/savchenko2026finitesections");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A full equivalence between weighted finite-section root summability and a coefficient moment at unit mass.",
        H("Savchenko’s finite-section summability conjecture"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("savchenko-unbounded-support"),
                DeclarationHandle.Create(Prefix + "HasUnboundedSupport"),
                H("Unbounded positive support"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Every natural index has a strictly larger index with positive coefficient. "
                    + "For a nonnegative sequence indexed by the naturals, this is equivalent to infinitely many positive coefficients."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("savchenko-first-positive"),
                DeclarationHandle.Create(Prefix + "firstPositive"),
                H("First positive coefficient"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The least index with positive coefficient is m. The zero-extension hypothesis f₀ = 0 puts m ≥ 1."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("savchenko-root-displacement"),
                DeclarationHandle.Create(Prefix + "theta"),
                H("Finite-section root displacement"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For n ≥ m under the theorem’s hypotheses, 1 + θₙ is the unique nonnegative solution of "
                    + "∑_{k=1}ⁿ fₖ xᵏ = 1 and is strictly greater than 1. The finite section is strictly increasing on the nonnegative reals. "
                    + "Its value at 1 is strictly below 1 because there is a positive coefficient past n, and a positive term makes it exceed 1 at a sufficiently large argument. "
                    + "The choice defining θ assigns zero at indices with no positive displacement. Indices below m lie outside the root series."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("savchenko-conjecture-one"),
                DeclarationHandle.Create(Prefix + "conjecture_one"),
                H("The weighted summability equivalence"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Let fₖ ≥ 0 for k ≥ 1, with infinitely many positive coefficients and summable total mass at most 1. "
                        + "Lean sets f₀ = 0, and the moment and coefficient mass both start at 1. For each real α ≥ 0, "
                        + "the series of nᵅ θₙ over n ≥ m converges if and only if the mass is 1 and the series of k^(α+1) fₖ over k ≥ 1 converges. "
                        + "This includes α = 0, where the right-hand condition is a finite first moment at unit mass.")),
                    Paragraph(Text("Put dₙ = 1 − ∑_{k=1}ⁿ fₖ and Sₙ = ∑_{0≤i<n} dᵢ. Expanding the finite-section equation gives "
                        + "m fₘ θₙ ≤ dₙ ≤ θₙ Sₙ. The upper inequality gives Sₙ₊₁ ≤ (1 + θₙ) Sₙ. Summability of the weighted displacements "
                        + "implies unweighted summability and bounds Sₙ by Sₘ exp(∑_{n≥m} θₙ). Consequently the deficits are summable, so they tend to zero "
                        + "and the mass is 1.")),
                    Paragraph(Text("At unit mass each deficit is the coefficient tail. Interchanging the nonnegative sums for the weighted deficits gives "
                        + "the inner weight ∑_{1≤n<k} nᵅ. For k ≥ 2, it is bounded above and below by positive constant multiples of k^(α+1). "
                        + "These bounds give the moment in the forward direction. In reverse, the moment bounds the weighted deficits and the lower "
                        + "deficit estimate uses m fₘ > 0 to bound the weighted root series."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("savchenko-2026-finite-section-summability"),
                    ResolutionKind.Proved)))));
}
