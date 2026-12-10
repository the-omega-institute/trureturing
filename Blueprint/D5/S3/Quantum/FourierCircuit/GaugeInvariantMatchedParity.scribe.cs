using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;
internal sealed class GaugeInvariantMatchedParityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Gauge-invariant extraction of matched null-line parity",
        H("Gauge-invariant extraction of matched null-line parity"), Blocks(
            Describe.Lean(DescribeId.Create("mub-orthogonal-signed-matching"), DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/GaugeInvariantMatchedParity.orthogonal_signed_matching"),
                H("Orthogonal matched null lines force the same signed matching"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Matched principal cofactors test squared null coordinates without fixing a gauge. The adjugate attachment to actual Gram data is separate from these algebraic endpoints."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mub-third-axis-parity"), DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/GaugeInvariantMatchedParity.third_axis_automatic"),
                H("Two axes in the same signed parity force the third into the opposite parity"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The result does not assume a fixed unsigned parity and does not assert all Born data pass the cofactor test."))), DescribeRole.Theorem))));
}
