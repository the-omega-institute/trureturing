using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Walks.Q61Native;

internal sealed class Q61NativeSameClockDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Walks/Q61Native/SameClock";
    private const string Digest =
        "Actual legal equal-duration prefixes with distinct common-suffix residuals.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, Digest, "evidence-not-specified-by-formal-manifest"),
        H("Actual same-clock prefixes on the two-below-angle graph"),
        Blocks(
            Paragraph(Text("At the exact positive square-root-of-two fixture from Theory sections "
                + "213.2–213.4, start with the literal zero-entry word E. Recursively choose the "
                + "legal ten-edge return P below the cut and M at or above it, carrying the true "
                + "common scalar gain and the integer count of M steps. The interval invariant keeps "
                + "every phase in the closed return interval. Integer linear independence over sqrt(2) "
                + "makes the phase sequence injective. Appending physical I returns pads each of the "
                + "first K+1 phases to duration 12+10K while preserving its phase, so the same legal "
                + "suffix S gives K+1 pairwise distinct residual payoffs. The theorem does not assume "
                + "row reachability and does not settle density, approximation rates or unrestricted "
                + "Questions 6.1–6.2.")),
            Describe.Lean(
                DescribeId.Create("same-clock-prefixes"),
                DeclarationHandle.Create(Module + ".same_clock_prefixes"),
                H("Actual K+1 prefixes have one physical clock and distinct residuals"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every natural K there is a family indexed by Fin(K+1) of "
                    + "legal A-to-A walks. Every walk has exactly 12+10K physical edges. For each "
                    + "family member, the whole-Bob minimum after appending the common two-edge suffix "
                    + "minus the prefix minimum equals z+d−1+(1−t)/3 for that member's recursively "
                    + "reached phase z. These residuals are pairwise unequal because the phase map is "
                    + "injective. The proof retains true scalar gains and the full three-coordinate row."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("idle-raw-row"),
                DeclarationHandle.Create(Module + ".idle_row"),
                H("Arbitrary legal idle padding retains phase and its true gain"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any actual legal A-to-A prefix whose zero-start endpoint row is raw(gain,z), with z in [ell,top], appending n copies of the physical two-edge I return gives raw(gain+n*gI,z) for every natural n. The idle gain is retained."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("padded-clock-length"),
                DeclarationHandle.Create(Module + ".paddedPrefix_length"),
                H("Legal padding gives the exact common physical clock"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For all natural K and j with j at most K, paddedPrefix(K,j) has length exactly 12+10K. It is clockPrefix(j) followed by 5*(K-j) copies of the two-edge I return; the bound ensures natural subtraction does not truncate desired padding."))),
                DescribeRole.Theorem))));
}
