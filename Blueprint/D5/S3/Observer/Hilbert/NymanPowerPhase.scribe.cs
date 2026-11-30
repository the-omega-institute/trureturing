using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Hilbert;

internal sealed class NymanPowerPhaseDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For integer bases at least 289, the power-supported Nyman synthesis symbol has its unique minimum on the closed interval from zero to twice pi at pi.",
        H("Minimizing phase of power-supported Nyman synthesis"),
        Blocks(Describe.Lean(
            DescribeId.Create("power-synthesis-sharp-at-pi"),
            DeclarationHandle.Create(
                "D5/S3/Observer/Hilbert/NymanPowerPhase.power_synthesis_sharp_at_pi"),
            H("The symbol at pi gives the sharp constant"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/HilbertOperators/baezduartebalazardlandreausaias2005autocorrelation")),
            Blocks(
                Paragraph(Text("For every integer base p at least 289, S_p(pi) is strictly smaller than S_p(theta) for every other theta from zero to twice pi. " +
                    "It is the greatest real m for which m times the weighted coefficient energy is at most the squared L2 norm of the actual positive-half-line synthesis. " +
                    "This applies to every finite cutoff and every complex coefficient vector supported on powers of p. " +
                    "The coefficient at index n has weight 1/n, and exponent zero allows index one.")),
                Paragraph(Text("Write theta as pi plus x. The odd harmonics contribute nonnegatively to half the symbol difference, and the first harmonic contributes b_p(1) times 1 minus cos(x). " +
                    "The inequality 1 minus cos(k x) at most k squared times 1 minus cos(x) bounds the losses at the even harmonics.")),
                Paragraph(Text("The autocorrelation at 1/p contributes 1/p from the interval from zero to one. " +
                    "In the interior of each unit interval from n to n+1 below p, the fractional part of t/p is t/p and the reciprocal of t is at least 1/(n+1). " +
                    "Summing the resulting harmonic bound gives b_p(1) at least (1+log p)/(2 sqrt(p)). " +
                    "The geometric bound for the squared-frequency-weighted even coefficients is 8(1+log p)/(p-8). " +
                    "The first bound strictly exceeds the second throughout the stated range.")),
                Paragraph(Text("The sharp-constant characterization transfers the strict symbol minimum to the actual synthesis. " +
                    "The estimate supplies a sufficient threshold. Bases below 289 and numerical enclosures for the optimum remain outside this result."))),
            DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Observer/Hilbert/NymanPowerSymbol"))
        ]));
}
