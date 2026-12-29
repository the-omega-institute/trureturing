using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Parking;

internal sealed class IntervalParkingAdjacentCutoffsDocument : IScribeDocumentDefinition
{
    private const string Result =
        "D5/S3/Combinatorics/Parking/IntervalParkingAdjacentCutoffs.result";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Counts of parking functions with bounded displacement determine the counts "
            + "at each adjacent bound.",
        H("Counting parking functions at adjacent cutoffs"),
        Blocks(
            Paragraph(Text("The cutoff bounds the displacement of each arrival. "
                + "Every preference and final space belongs to the given street. The "
                + "empty street has one preference list.")),
            Describe.Lean(DescribeId.Create("exact-adjacent-counts"),
                DeclarationHandle.Create(Result),
                H("Either adjacent cutoff determines the other"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/celano2025intervalparking")),
                Blocks(
                    Paragraph(Text("The final car parks at the vacancy between two successful "
                        + "smaller words. An arrival mask chooses positions for the left word, "
                        + "and the right word is shifted by the vacancy coordinate. The last "
                        + "preference can use any position at or before the vacancy within the "
                        + "displacement bound. The two inverse maps give the exact count.")),
                    Paragraph(Text("Encode each sequence by its exponential generating series. "
                        + "The last-car split gives a quadratic differential equation for that "
                        + "series. Taking the reciprocal makes the equation linear. The low "
                        + "coefficients agree at adjacent cutoffs, so the correction polynomial "
                        + "can be computed from either input series.")),
                    Paragraph(Text("Subtract the two reciprocal equations. The difference has "
                        + "constant coefficient zero, and each higher coefficient is determined "
                        + "successively. Add the difference to the reciprocal at the lower "
                        + "cutoff, or subtract it from the reciprocal at the higher cutoff. "
                        + "Inverting recovers the desired counting series."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(ProblemSlugRef.Create("interval-parking-adjacent-cutoffs"),
                    ResolutionKind.Proved))), []));
}
