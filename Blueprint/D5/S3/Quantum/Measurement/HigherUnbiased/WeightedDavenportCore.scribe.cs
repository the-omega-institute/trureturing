using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.HigherUnbiased;

internal sealed class WeightedDavenportCoreDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Measurement/HigherUnbiased/WeightedDavenportCore.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "WeightedDavenportCore", H("Weighted Davenport Core"), Blocks(
            Paragraph(Text("Literal three-dimensional quaternion rotation trace, real symmetric Davenport matrix and exact characteristic quartic with adjugate norm; genuine spectral strict bound over unit quadratic forms.")),
            Describe.Lean(DescribeId.Create("sq-frob"), DeclarationHandle.Create(Prefix + "sqFrob"),
                H("sqFrob"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Squared Frobenius norm of a real finite matrix."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("adj3"), DeclarationHandle.Create(Prefix + "adj3"),
                H("adj3"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Explicit three-by-three adjugate."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("adj3-eq-adjugate"), DeclarationHandle.Create(Prefix + "adj3_eq_adjugate"),
                H("adj3 eq adjugate"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("adj3 eq adjugate."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("q-rotation"), DeclarationHandle.Create(Prefix + "qRotation"),
                H("qRotation"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Real three-dimensional quaternion rotation numerator."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("davenport"), DeclarationHandle.Create(Prefix + "davenport"),
                H("davenport"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Literal symmetric Davenport matrix for the quaternion trace functional."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("davenport-hermitian"), DeclarationHandle.Create(Prefix + "davenport_hermitian"),
                H("davenport hermitian"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("davenport hermitian."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("davenport-quadratic"), DeclarationHandle.Create(Prefix + "davenport_quadratic"),
                H("davenport quadratic"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("davenport quadratic."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("davenport-det"), DeclarationHandle.Create(Prefix + "davenport_det"),
                H("davenport det"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Determinant quartic, with explicit adjugate-square coefficient."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("quadratic-lt-of-no-root"), DeclarationHandle.Create(Prefix + "quadratic_lt_of_no_root"),
                H("quadratic lt of no root"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A symmetric matrix with no determinant root at or above c has all unit quadratic forms below c."))), DescribeRole.Theorem)
        )));
}
