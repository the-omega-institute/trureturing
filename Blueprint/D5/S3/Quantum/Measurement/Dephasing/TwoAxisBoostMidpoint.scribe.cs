using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.Dephasing;

internal sealed class TwoAxisBoostMidpointDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Four spin-filter order differences constrain the eigenstate errors of a fixed channel.",
        H("Midpoint measurements on two Pauli axes"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("midpoint-stability"),
                DeclarationHandle.Create("D5/S3/Quantum/Measurement/Dephasing/TwoAxisBoostMidpoint.midpoint_stability"),
                H("Two-axis slope, bias and error bounds"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For each of two axes let a be the response slope and b the bias. Assume a common real boost strength beta in [3/4,1). On each axis both absolute residuals between a and (1−b²)/(1±beta b) are at most e, with e at most 1/4. Assume |a|+|b|≤1 on each axis and a² plus the sum of the two squared biases at most one for each slope.")),
                    Paragraph(Text("Each slope is at least 1−e, each absolute bias is at most e, and each worst Pauli eigenstate error (1−a+|b|)/2 is at most e. The sum of squared biases forces one bias into [−3/4,3/4]. The favorable denominator gives a lower bound on its slope. The coupled ball constraint then forces both biases into that interval.")),
                    Paragraph(Text("The scalar constraints describe affine Pauli responses of the same reduced channel in both filter orderings. The two signed residuals are the midpoint expectation differences divided in magnitude by the calibrated boost strength. A laboratory implementation uses the accepted outcome of a conditional filter with Pauli axis fixed on each trial.")),
                    Paragraph(Text("Matrix replay https://github.com/the-omega-institute/trureturing-experiments/blob/3038d35face6a19c2bab915964e2b1fbcd122c0a/experiments/quantum-geometry/fixed-pinching-lorentz-covariance/README.md#two-calibrated-axes-bound-errors-of-a-fixed-channel"))),
                DescribeRole.Theorem)), []));
}
