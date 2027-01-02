using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.HigherUnbiased;

internal sealed class QuaternionTraceMaximumDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Measurement/HigherUnbiased/QuaternionTraceMaximum.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "QuaternionTraceMaximum", H("Quaternion Trace Maximum"), Blocks(
            Paragraph(Text("Literal quaternion product, quaternion rotation multiplication and orthogonality, plus finite plane-rotation perturbations forcing a trace maximizer to have symmetric rotated matrix.")),
            Describe.Lean(DescribeId.Create("q-product"), DeclarationHandle.Create(Prefix + "qProduct"),
                H("qProduct"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("qProduct."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("q-product-norm"), DeclarationHandle.Create(Prefix + "qProduct_norm"),
                H("qProduct norm"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("qProduct norm."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("q-rotation-mul"), DeclarationHandle.Create(Prefix + "qRotation_mul"),
                H("qRotation mul"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("qRotation mul."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("q-rotation-scale"), DeclarationHandle.Create(Prefix + "qRotation_scale"),
                H("qRotation scale"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("qRotation scale."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("q-rotation-right-orthogonal"), DeclarationHandle.Create(Prefix + "qRotation_right_orthogonal"),
                H("qRotation right orthogonal"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("qRotation right orthogonal."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("q-rotation-det-one"), DeclarationHandle.Create(Prefix + "qRotation_det_one"),
                H("qRotation det one"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("qRotation det one."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("positive-plane-test"), DeclarationHandle.Create(Prefix + "positive_plane_test"),
                H("positive plane test"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("positive plane test."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("trace-max-symmetric"), DeclarationHandle.Create(Prefix + "trace_max_symmetric"),
                H("trace max symmetric"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A proper-rotation trace maximum has symmetric rotated matrix; proven by finite quaternion plane perturbations."))), DescribeRole.Theorem)
        )));
}
