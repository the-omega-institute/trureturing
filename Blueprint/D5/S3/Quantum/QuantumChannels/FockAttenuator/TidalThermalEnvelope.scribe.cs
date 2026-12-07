using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.QuantumChannels.FockAttenuator;

internal sealed class TidalThermalEnvelopeDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/QuantumChannels/FockAttenuator/TidalThermalEnvelope.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which hold maximizes the reciprocal tidal envelope?",
        H("Bound over all positive hold times"),
        Blocks(
            Describe.Lean(DescribeId.Create("envelope"), DeclarationHandle.Create(Module + "envelope"),
                H("Scaled duration envelope"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The envelope is x squared times exp(−(1−a)x), divided by 1−exp(−x). Here x is positive and a lies in [0,1)."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("hold-slope"), DeclarationHandle.Create(Module + "holdSlope"),
                H("Stationary equation"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("H(x) is twice the reciprocal of x minus the reciprocal of exp(x)−1."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("classification"), DeclarationHandle.Create(Module + "classification"),
                H("Maximum at fixed damping and uniform bound"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The unique positive root r of 2(1−exp(−r))=r belongs to (1,2). Write C for r squared divided by exp(r)−1. For all x>0 and 0≤a<1 the envelope is at most C/(1−a)². Equality holds exactly when a=0 and x=r.")),
                    Paragraph(Text("For 0<a<1 the rescaled duration (1−a)x is positive and strictly smaller than x. Exponential monotonicity strictly increases the denominator when restoring x. At a=0 the comparison becomes the exact scalar maximization in "), Ref("D5/S3/Quantum/QuantumChannels/FockAttenuator/TidalNoiseRatio"), Text(".")),
                    Paragraph(Text("At x=0 the displayed denominator vanishes. At a=1 the rescaled duration is zero and the proposed bound has a zero denominator. Negative a can invalidate the bound. For a<0 and x=r/(1−a), the rescaled duration is r and the actual denominator is strictly smaller than its rescaled counterpart.")),
                    Paragraph(Text("For each a<1 write b=1−a. The envelope attains its unique maximum at the unique positive root of H(x)=b. That root lies in the open interval (1/b,2/b). This part also admits negative a.")),
                    Paragraph(Text("The inequality 2 sinh(x/2)>x bounds the derivative of H by −1/x². The bounds 1/x<H(x)<2/x bracket its root. The logarithmic derivative of the envelope has the sign of H(x)−b.")),
                    Paragraph(Text("For the reciprocal tidal model x=dt, a=|k|/d and d is the loaded energy linewidth. Positive material loss and the bound on collective radiative damping give a<1. For fixed a, the envelope at its maximizing hold gives the tightest bound from this factor. The rates come from the prescribed weak-field model.")),
                    Paragraph(Text("Reproducible calculation https://github.com/the-omega-institute/trureturing-experiments/blob/74eab1116970b4d369677afca0a7372cb7dfb384/experiments/quantum-geometry/interior-clock-mass/tt-reciprocal-tidal-link.md#what-the-receiver-can-observe"), Text(" Fixed-damping replay https://github.com/the-omega-institute/trureturing-experiments/blob/1542e48b73b0aaa13c035bbdfcc27c47bce8e984/experiments/quantum-geometry/interior-clock-mass/tt-reciprocal-tidal-link.md#maximizing-the-envelope-at-fixed-damping"))), DescribeRole.Theorem))));
}
