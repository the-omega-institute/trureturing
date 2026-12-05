using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.LabelledQubit;

internal sealed class LaboratoryFrameDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The four-by-four laboratory matrix first applies the native gate and then the throat. It maps the signed columns of each vertex frame to the signed columns of the next one.",
        H("Transport between laboratory vertex frames"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("act-orthogonal"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/LaboratoryFrame.act_orthogonal"),
                H("Orthogonality of the native beat"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For each of the 64 addresses the transpose of its complete beat matrix multiplied by the matrix equals the identity. The image columns are an orthonormal frame up to signs and permutation."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("act-trace"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/LaboratoryFrame.act_trace"),
                H("Trace under the native action"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Conjugation by the complete beat preserves the trace of every real four-by-four matrix. Cyclicity of the trace reduces this to orthogonality."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("act-mul"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/LaboratoryFrame.act_mul"),
                H("Products under the native action"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For each native address the action on a product of two arbitrary real matrices equals the product of their images, since the intervening transpose and beat multiply to the identity."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("act-squarenormalize"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/LaboratoryFrame.act_squareNormalize"),
                H("Normalized squaring commutes with transport"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Applying trace-normalized matrix squaring after a native beat gives the beat applied to the trace-normalized square. The formula uses the same inverse scalar as the matrix update, also when the trace of the square vanishes."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("act-dephase"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/LaboratoryFrame.act_dephase"),
                H("Dephasing in the transported frame"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At every real retention parameter, dephasing the conjugated matrix in the permuted frame equals conjugating the matrix dephased in the original frame. The four rank-one axis projectors are permuted because changing a column sign leaves its projector fixed."))), DescribeRole.Theorem))));
}
