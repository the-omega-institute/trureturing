using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.Dephasing;

internal sealed class WalshClockChannelGapDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A fixed quantum channel attains the sharp trace-distance cost of Walsh clock whitening.",
        H("Fixed-channel approximation to Walsh spin-clock whitening"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("walsh-clock-channel-success-weighted-lower-bound"),
                DeclarationHandle.Create("D5/S3/Quantum/Measurement/Dephasing/WalshClockChannelGap.walsh_clock_channel_lower"),
                H("Every positive fixed branch obeys the success-weighted lower bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use the common product Walsh coordinates with two spin labels and four spectator labels. For a real pinching strength eta at most one, a single positive complex-linear map has a total success-weighted half trace-norm cost at least the gap times its trace on the identity. The gap is 3(eta/8−eta/[8(2−eta)]). The trace on the identity is the sum of the success weights. For 0<eta≤1 and positive total weight, the weighted result bounds the worst conditional trace distance. For a trace-nonincreasing success branch the weights are probabilities. Each of the three matching-spin, wrong-spectator diagonal entries is constrained by the input noise floor. Their projective tests cover the eight outputs three times."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("walsh-clock-channel-mixed-unitary-attainment"),
                DeclarationHandle.Create("D5/S3/Quantum/Measurement/Dephasing/WalshClockChannelGap.walsh_clock_channel_attained"),
                H("One fixed mixed-unitary channel attains the bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every label and every eta in the closed unit interval, the attaining channel has half trace-norm error equal to the gap. The complete Kraus family mixes identity with probability one half and four binary Walsh shifts flipping the spin bit with probability one eighth each. The error is a difference of orthogonal positive diagonal operators. At eta=0 the target formula is understood algebraically."))),
                DescribeRole.Theorem)
        ), []));
}
