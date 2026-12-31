using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ExactResource;
internal sealed class QuquartStrictKrausCertificateDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "QuquartStrictKrausCertificate", H("Sparse modular certificate for ququart SIO support independence"), Blocks(
            Paragraph(Text("A literal ninety-six-column certificate is verified by exact sparse elimination in the finite ring modulo 101. Each of 417 elementary row updates is checked by definitional equality. Ninety-six reverse pivots are cancelled by literal field-element inverses. The proof certifies injectivity of the actual selected sparse matrix without native_decide or floating arithmetic.")),
            Describe.Lean(DescribeId.Create("insert-eval"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausCertificate.insert_eval"),
                H("Insertion preserves the sparse linear form"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The exact sparse row insertion updates the evaluation by the inserted coefficient times its coordinate."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("combine-eval"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausCertificate.combine_eval"),
                H("Sparse row subtraction preserves the corresponding linear relation"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The verified sparse combination represents an elementary row elimination over the exact residue ring."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("all-variables-zero"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausCertificate.all_variables_zero"),
                H("Every solution of the literal sparse system is zero"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The 417 exact eliminations and 96 back substitutions establish that the original 96 selected linear forms have trivial common kernel."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("sparse-matrix-injective"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausCertificate.sparseMatrix_injective"),
                H("Injectivity of the literal modular selected matrix"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual matrix obtained from the original sparse rows has an injective multiplication map."))), DescribeRole.Theorem)
        )));
}
