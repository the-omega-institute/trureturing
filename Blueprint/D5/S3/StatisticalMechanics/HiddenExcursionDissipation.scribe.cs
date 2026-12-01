using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics;

internal sealed class HiddenExcursionDissipationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact dissipation range for a stationary excursion observer and a fixed jump activity.",
        H("Hidden dissipation at fixed observed dynamics"),
        Blocks(
            Paragraph(Text(
                "Short-time cross-correlations constrain stationary entropy production even when "
                    + "the observation identifies microscopic states. For an oscillatory eigenfunction, "
                    + "stationary flux aggregation also preserves the eigenfunction equation. At fixed "
                    + "support size and positive coherence, any sequence approaching the Ma, Zhang "
                    + "and Gu bound has a regular-ring limit and disk factor one. A fixed disk "
                    + "factor below one therefore gives a positive gap above the published bound.")),
            Describe.Lean(
            DescribeId.Create("fixed-observer-activity-dissipation"),
            DeclarationHandle.Create(
                "D5/S3/StatisticalMechanics/HiddenExcursionDissipation.fixed_observer_and_activity"),
            H("Exact entropy-production range"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Entropy/fiusa2026excursions")),
            Blocks(Paragraph(Text(
                "A stationary three-state cycle admits a five-state lift that replaces one state by a hidden triangle. "
                + "The stationary distribution projects to the original law, the matrix exponential intertwines "
                + "the observation for every time, and microscopic jump activity stays fixed. At total hidden "
                + "exit rate κ, tuning the logarithmic forward-to-reverse rate ratio changes the hidden-cycle "
                + "affinity and attains every finite entropy-production rate at or above the coarse rate. "
                + "The finite-state jump-process interpretation identifies the projected excursion paths. "
                + "An observer that assigns counts to the coarse edges has the same count and duration law "
                + "throughout the family."))),
            DescribeRole.Theorem))));
}
