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
                    Paragraph(Text("The second derivative of the exponential quotient has a positive numerator. Its derivative reduces to exponential terms controlled by the zero endpoint and a positive derivative. A lower bound proportional to the reciprocal duration excludes a small interval near zero before applying compact minimization.")),
                    Paragraph(Text("In the flat-space, weak-field first-pass model, the two resonant modes have constant coupling rates and a common loaded energy linewidth Γ. The narrowband rotating-wave and Markov approximations give x=ΓT, A=|Z|²γgAγgB/Γ² and B=NBγmB/Γ. Here Z is the passive propagation amplitude, γgA and γgB are the radiative linewidths, γmB is the receiver material linewidth, and NB is its bath occupation. The first-pass duration is capped at Tmax≤D/c, so L=ΓTmax.")),
                    Paragraph(Text("For positive transmission the finite-window single-rail criterion in ThermalSingleRail.classification reduces to |λ|²>threshold, where λ is the input coherence amplitude. The minimum is the smallest required coherence squared allowed by the window cap. "), Ref("D5/S3/Quantum/QuantumChannels/FockAttenuator/ThermalSingleRail")),
                    Paragraph(Text("At A=0 the physical threshold division is undefined and Lean's totalized threshold is the zero function. At B=0 the occupation and threshold vanish. Both zero cases preclude strict convexity. At L≤0 the allowed interval is empty.")),
                    Paragraph(Text("Model and reproducible calculation: https://github.com/the-omega-institute/trureturing-experiments/blob/7e84c8ee355b3e0f5374ce59a755ff5da97cb98a/experiments/quantum-geometry/interior-clock-mass/tt-passive-tidal-link.md#distinct-duration-optima"))), DescribeRole.Theorem))));

    private static DocumentBlock Define(string name, string title, string body) =>
        Describe.Lean(DescribeId.Create(name), DeclarationHandle.Create(Module + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(body))), DescribeRole.Definition);
}
