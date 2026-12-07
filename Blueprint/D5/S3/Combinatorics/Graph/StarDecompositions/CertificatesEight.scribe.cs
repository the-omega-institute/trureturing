using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.StarDecompositions;
internal sealed class CertificatesEightDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/StarDecompositions/CertificatesEight.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Score certificates for eight.", H("Score certificates for eight"), Blocks(
            Describe.Lean(DescribeId.Create("star-certificates-eight-1"),
                DeclarationHandle.Create(Prefix + "checked8"),
                H("Checked score rows at k equal to 8"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For k equal to 8, a part list in the corresponding batch has a successful score certificate whenever its sum of the smaller part sizes lies between 9 and 15 inclusive. The batch lists the bounded candidate part sizes after removing valid deletion cases. Kernel computation checks that the row sizes cover that batch and that the score checker accepts every row."))),
                DescribeRole.Theorem))));
}
