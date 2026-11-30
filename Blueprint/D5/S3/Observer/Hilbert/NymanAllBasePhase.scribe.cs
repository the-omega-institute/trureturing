using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Hilbert;

internal sealed class NymanAllBasePhaseDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The alternating phase minimizes the Nyman symbol at every integer base at least two.",
        H("The minimizing phase at every integer base"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("power-synthesis-sharp-at-pi-all-bases"),
                DeclarationHandle.Create(
                    "D5/S3/Observer/Hilbert/NymanAllBasePhase.power_synthesis_sharp_at_pi_all_bases"),
                H("The sharp constant at every integer base"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/HilbertOperators/baezduartebalazardlandreausaias2005autocorrelation")),
                Blocks(
                Paragraph(Text("For every integer p at least two, the symbol has its unique minimum at pi on the closed phase interval from zero to twice pi. At that phase the symbol is the greatest constant whose product with the coefficient energy weighted by 1/n is bounded above by the squared norm of the actual positive-half-line synthesis. This holds over all finite cutoffs and all complex coefficient vectors supported on powers of p, including exponent zero.")),
                Paragraph(Text("Write r for 1 divided by sqrt(p) and T for 1 minus Euler's constant plus log(2 pi). For k at least one, the cosine coefficient is twice the lag-k Gram coefficient. Subtract it from r^k(T + k log(p)) plus (pi squared divided by 36) r^(3k) to obtain a nonnegative deficit bounded by r^(7k)/12.")),
                Paragraph(Text("Summing the geometric and first-moment parts of r^k(T + k log(p)) together shows that their combined series is minimized at pi. The geometric correction contributes at least (1 + cos(theta)) r^3/20 relative to pi. Only odd harmonics contribute adversely to the deficit, and their total loss is at most (1 + cos(theta)) r^3/23. The strict positive margin away from pi identifies the minimizer. The existing sharp-synthesis characterization then gives the claimed constant."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Observer/Hilbert/NymanAutocorrelationCorrection")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Observer/Hilbert/NymanPowerPhase")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Observer/Hilbert/NymanPowerSymbol"))
        ]));
}
