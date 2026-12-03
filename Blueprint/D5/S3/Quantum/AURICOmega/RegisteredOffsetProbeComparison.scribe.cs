using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class RegisteredOffsetProbeComparisonDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A common scalar offset lets a projective comparison recover a signed tangent reading.",
        H("Offset probes in a registered normal return"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("registered-offset-probe-comparison"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RegisteredOffsetProbeComparison.registered_offset_probe_comparison"),
                H("The offset comparison has exact integer normalization"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The same scalar offset prepares the incoming tangent probe and the analyzer in the initial normal frame.")),
                    Paragraph(Text("The closed normal word conjugates the incoming probe after registration. The real part contributes four times the squared right norm to its dot with the analyzer.")),
                    Paragraph(Text("The two squared norms give the normalization for the squared projective comparison. For unit tangent probes and positive scales, its readout increases strictly with the signed tangent dot."))),
                DescribeRole.Theorem))));
}
