using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.TraceClass;

internal sealed class TraceNormEqualityDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Analysis/TraceClass/TraceNormEquality";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Trace norm equality and norming operators", H("Trace norm equality and norming operators"), Blocks(
            Describe.Lean(DescribeId.Create("bochner-trace-norm-equality"),
                DeclarationHandle.Create(Owner + ".polarPairing_ae_of_norm_integral_eq"), H("One contraction attains the trace norm almost everywhere"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("The real part of the trace pairing with the polar factor of the integral has a nonnegative deficit. If the average attains the triangle bound, the integral of that deficit vanishes."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("trace-norm-eigenvectors"),
                DeclarationHandle.Create(Owner + ".tracePairing_norming_acts_on_eigenbasis"), H("The contraction acts by the eigenvalue sign"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("Saturation of the real trace pairing makes every weighted deficit vanish on the spectral basis. The contraction fixes positive eigenvectors and negates negative eigenvectors."))),
                DescribeRole.Theorem))));
}
