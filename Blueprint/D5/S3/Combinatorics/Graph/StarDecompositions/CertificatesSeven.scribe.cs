using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.StarDecompositions;
internal sealed class CertificatesSevenDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/StarDecompositions/CertificatesSeven.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Score certificates for seven.", H("Score certificates for seven"), Blocks(
            Describe.Lean(DescribeId.Create("star-certificates-seven-1"),
                DeclarationHandle.Create(Prefix + "checked7"),
                H("Checked score rows at k equal to 7"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For k equal to 7, a part list in the corresponding batch has a successful score certificate whenever its sum of the smaller part sizes lies between 8 and 13 inclusive. The batch lists the bounded candidate part sizes after removing valid deletion cases. Kernel computation checks that the row sizes cover that batch and that the score checker accepts every row."))),
                DescribeRole.Theorem))));
}
