using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.QuantumChannels.FockAttenuator;

internal sealed class TidalNoiseRatioDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/QuantumChannels/FockAttenuator/TidalNoiseRatio.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The ratio of weak tidal transfer to thermal loading",
        H("Maximum over positive windows"),
        Blocks(
            Describe.Lean(DescribeId.Create("ratio"), DeclarationHandle.Create(Module + "ratio"),
                H("The thermal ratio"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At dimensionless duration x, divide x squared by exp(x) minus one. Positive x gives a positive denominator."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("classification"), DeclarationHandle.Create(Module + "classification"),
                H("Unique balance root and maximum"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("There is a unique positive root r of 2(1−exp(−r))=r and it lies between one and two. Every positive duration x has ratio at most the ratio at r, with equality exactly at r.")),
                    Paragraph(Text("The balance function is positive through x=1, strictly decreases from x=1 onward and is negative at x=2. Its sign determines the derivative of the ratio. The domain excludes zero, where the balance equation has an additional root and the formula has a zero denominator.")),
                    Paragraph(Text("The maximum supplies the constant in the all-duration material-noise bound for a reciprocal near-zone tidal link. The channel model derives the dimensionless duration and its coupling and damping weights separately.")),
                    Paragraph(Text("Reproducible calculation https://github.com/the-omega-institute/trureturing-experiments/blob/74eab1116970b4d369677afca0a7372cb7dfb384/experiments/quantum-geometry/interior-clock-mass/tt-reciprocal-tidal-link.md"))), DescribeRole.Theorem))));
}
