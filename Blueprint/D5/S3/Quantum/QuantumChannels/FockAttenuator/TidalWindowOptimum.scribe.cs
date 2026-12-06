using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.QuantumChannels.FockAttenuator;

internal sealed class TidalWindowOptimumDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/QuantumChannels/FockAttenuator/TidalWindowOptimum.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which positive window minimizes the coherence threshold in the equal-linewidth model?",
        H("The exact thermal threshold"),
        Blocks(
            Define("transmission", "Transmission", "A positive dimensionless transfer coefficient A gives power transmission A times x squared times exp(−x) over a window x in loaded linewidth units."),
            Define("occupation", "Received bath occupation", "For positive bath weight B, a vacuum-prepared receiver accumulates B times (1−exp(−x)) when the source bath and the radiative input are in vacuum."),
            Define("threshold", "Required coherence squared", "Multiply the received occupation by one plus that occupation minus transmission and divide by transmission."),
            Describe.Lean(DescribeId.Create("classification"), DeclarationHandle.Create(Module + "classification"),
                H("Strict convexity and the unique capped optimum"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("For all positive A and B the threshold is strictly convex on the positive half-line. On every convex set contained in that half-line, any two minimizing points coincide.")),
                    Paragraph(Text("For every positive cutoff L the threshold attains its minimum at a point with 0 < x ≤ L. Strict convexity makes this point unique. A passive physical link uses parameters for which the transmission lies in [0,1].")),
                    Paragraph(Text("The second derivative of the exponential quotient has a positive numerator. Its derivative reduces to exponential terms controlled by the zero endpoint and a positive derivative. A lower bound proportional to the reciprocal duration excludes a small interval near zero before applying compact minimization."))), DescribeRole.Theorem))));

    private static DocumentBlock Define(string name, string title, string body) =>
        Describe.Lean(DescribeId.Create(name), DeclarationHandle.Create(Module + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(body))), DescribeRole.Definition);
}
