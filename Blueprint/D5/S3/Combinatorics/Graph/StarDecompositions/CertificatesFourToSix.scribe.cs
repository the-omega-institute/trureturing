using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.StarDecompositions;
internal sealed class CertificatesFourToSixDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/StarDecompositions/CertificatesFourToSix.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Score certificates for four through six.", H("Score certificates for four through six"), Blocks(
            Describe.Lean(DescribeId.Create("star-certificates-four-to-six-1"),
                DeclarationHandle.Create(Prefix + "checked4"),
                H("Checked score rows at k equal to 4"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For k equal to 4, a part list in the corresponding batch has a successful score certificate whenever its total order lies between 3 and 15 inclusive. The batch lists the bounded candidate part sizes after removing valid deletion cases. Kernel computation checks that the row sizes cover that batch and that the score checker accepts every row."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("star-certificates-four-to-six-2"),
                DeclarationHandle.Create(Prefix + "checked5"),
                H("Checked score rows at k equal to 5"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For k equal to 5, a part list in the corresponding batch has a successful score certificate whenever its sum of the smaller part sizes lies between 6 and 9 inclusive. The batch lists the bounded candidate part sizes after removing valid deletion cases. Kernel computation checks that the row sizes cover that batch and that the score checker accepts every row."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("star-certificates-four-to-six-3"),
                DeclarationHandle.Create(Prefix + "checked6"),
                H("Checked score rows at k equal to 6"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For k equal to 6, a part list in the corresponding batch has a successful score certificate whenever its sum of the smaller part sizes lies between 7 and 11 inclusive. The batch lists the bounded candidate part sizes after removing valid deletion cases. Kernel computation checks that the row sizes cover that batch and that the score checker accepts every row."))),
                DescribeRole.Theorem))));
}
