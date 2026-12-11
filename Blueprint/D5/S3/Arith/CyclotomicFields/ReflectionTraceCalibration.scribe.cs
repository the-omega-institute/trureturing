using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;
internal sealed class ReflectionTraceCalibrationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Recover the wild row without a field residue or a norm sign",
        H("Recover the wild row without a field residue or a norm sign"), Blocks(
            Describe.Lean(DescribeId.Create("reflection-trace-cubic-residue"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/ReflectionTraceCalibration.arbitrary_residue_from_centered"),
                H("The centered square and cube recover the residue"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The written local attachment uses the exact trace-dual ideal formula for the break-one different. In the quotient by the square of the maximal ideal, divided trace adds the constant and linear coefficients. Centering gives square trace minus the residue squared and cube trace minus twice the residue cubed; their ratio recovers the residue over the odd prime field."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("reflection-trace-fixed-calibration"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/ReflectionTraceCalibration.fixed_pairing_recovers_residue"),
                H("One calibrated trace pairing gives a fixed linear residue row"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Choose once a centered integral calibration element with nonzero square trace. Its pairing with a generic input recovers the residue linearly, without a norm-sign test or factorization. The field attachment remains written."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("reflection-trace-wild-zero-minor"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/ReflectionTraceCalibration.paired_trace_determinant"),
                H("The divided trace minor is the negative square of the residue-jet minor"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("With one input equal to one, the minor gives a calibration-free zero test for the wild digit. This does not assert that an exceptional golden layer has been found."))), DescribeRole.Theorem))));
}
