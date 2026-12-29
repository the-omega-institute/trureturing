using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;
internal sealed class GoldenSecondLayerHighReadoutDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "GoldenSecondLayerHighReadout", H("High fundamental Laurent readout"), Blocks(
            Describe.Lean(DescribeId.Create("high-convolution-coefficient"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenSecondLayerHighReadout.high_convolution_coefficient"),
                H("Leading translation isolates the high coefficient"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a supplied coefficient vector L monic at w, supported on multiples of p with every other nonzero coefficient a satisfying a+m at most w, and a coefficient vector D vanishing above m, the literal negative convolution of L with D(X^p)-D(X) has coefficient D(i-w) at every index i>w not divisible by p. This uses the stated support conditions, without assuming or proving them for a cyclotomic polynomial."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("high-divisor-readout"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenSecondLayerHighReadout.high_divisor_readout"),
                H("One positive multiple remains above half the cutoff"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For the actual protected Laurent divisor readout, when the zeroth coefficient vanishes and 0<i<d with d at most 2i, the readout is exactly i times the coefficient at i. No polynomial or primality hypothesis is needed for this finite sum identity."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("high-frobenius-divisor-readout"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenSecondLayerHighReadout.high_frobenius_divisor_readout"),
                H("Exact high fundamental row of the Frobenius-difference convolution"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Combining the actual protected divisorReadout with the leading-translation identity under the explicit monic, support, cutoff and zero-coefficient hypotheses proves the exact value i times D(i-w). This is the finite convolution/readout core of the conditional second-layer conductor criterion. The reciprocal cyclotomic support computation, normalized logarithmic congruences, triangular lifting and census, and the number-field attachment remain written arithmetic, not native conclusions of this module."))), DescribeRole.Theorem))));
}
