using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Hilbert;

internal sealed class NymanPowerSymbolDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The minimum of the fractional-part autocorrelation symbol gives the exact half-line synthesis bound on powers of a fixed integer base.",
        H("Sharp half-line bound for power-supported Nyman synthesis"),
        Blocks(
            Paragraph(Text("Fix an integer base p at least two. Let A(lambda) be the integral of the product of the fractional parts of t and lambda*t against dt/t^2 on the positive half-line. " +
                "The lag-k coefficient is p^(k/2) A(p^(-k)). The real Fourier symbol is the lag-zero coefficient plus twice the cosine series of the positive lags.")),
            Describe.Lean(
                DescribeId.Create("power-synthesis-sharp"),
                DeclarationHandle.Create(
                    "D5/S3/Observer/Hilbert/NymanPowerSymbol.power_synthesis_sharp"),
                H("The symbol minimum is the greatest uniform lower bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/HilbertOperators/baezduartebalazardlandreausaias2005autocorrelation"),
                    LibraryNoteRef.Create("D5/L/HilbertOperators/gray2006toeplitz")),
                Blocks(
                    Paragraph(Text("The cosine series converges absolutely and uniformly. The symbol attains its minimum on the closed interval from zero to twice pi. " +
                        "Its minimum is the greatest real constant C such that for every finite cutoff and all complex coefficients supported on powers of p, " +
                        "the squared L2 norm of the actual synthesis is at least C times the sum of squared coefficient moduli with weights 1/n.")),
                    Paragraph(Text("After changing to reciprocal coordinates and rescaling, the Gram entries depend only on the difference of the two exponents. " +
                        "Splitting the autocorrelation integral at one and at the reciprocal dilation bounds the coefficients by a summable geometric sequence with a linear factor.")),
                    Paragraph(Text("Integrating the symbol times the squared modulus of a finite trigonometric polynomial gives that vector's Gram energy. " +
                        "For the reverse bound, finite phase vectors on consecutive exponents give normalized energies with lag weights max(0, 1-k/N). " +
                        "These energies converge to the symbol at the chosen phase, including at a minimizer. Rescaling the coefficients at the arithmetic indices gives the identical quotient for the original synthesis.")),
                    Paragraph(Text("The result applies separately to each integer base, including composite bases. It characterizes the optimum without identifying a minimizing phase or its numerical value."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Observer/Hilbert/NymanBeurlingFiniteGramDistance"))
        ]));
}
