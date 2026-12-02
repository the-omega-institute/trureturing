using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Hilbert;

internal sealed class NymanPhaseEnclosureDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The alternating phase of the power symbol lies in an explicit asymmetric interval.",
        H("An enclosure at the alternating Nyman phase"),
        Blocks(Describe.Lean(
            DescribeId.Create("symbol-pi-closed-enclosure"),
            DeclarationHandle.Create(
                "D5/S3/Observer/Hilbert/NymanPhaseEnclosure.symbol_pi_closed_enclosure"),
            H("An explicit enclosure for the symbol at pi"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/HilbertOperators/baezduartebalazardlandreausaias2005autocorrelation")),
            Blocks(
                Paragraph(Text("For every integer p at least two set r to the reciprocal of sqrt(p), and B to log(2 pi) minus Euler's constant. "
                    + "The central expression M is (B - r)/(1 + r) minus r log(p)/(1 + r)^2. "
                    + "The value of the power-supported Nyman symbol at pi lies between M minus 5 r^3/(12(1 - r^6)) "
                    + "and M plus 5 r^6/(12(1 - r^6)).")),
                Paragraph(Text("Write the diagonal autocorrelation as the integral of the squared fractional part divided by t squared. "
                    + "On an open unit cell starting at j, subtract this integrand from twice the fractional part divided by t. "
                    + "The difference is 1 minus j squared divided by t squared, whose cell integral is 1/(j + 1). "
                    + "Summation gives a harmonic number, and the factorial integral, Stirling limit and harmonic limit give the diagonal value B.")),
                Paragraph(Text("For k at least one, apply the reciprocal-integer enclosure at p^k. "
                    + "Twice the lag-k coefficient is r^k times (1 + B + k log(p)), with a nonnegative error at most (5/12) r^(3k). "
                    + "At pi the cosine sends each lag to its parity sign. Geometric and first-moment sums give M. "
                    + "Omitting the even residuals bounds the total from below, and omitting the odd residuals bounds it from above.")),
                Paragraph(Text("For integer bases at least 289, the unique-minimum theorem identifies this same symbol value as the sharp synthesis constant. "
                    + "The enclosure holds at pi for every integer base at least two."))),
            DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Observer/Hilbert/NymanAutocorrelationEnclosure")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Observer/Hilbert/NymanPowerPhase")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Observer/Hilbert/NymanPowerSymbol"))
        ]));
}
