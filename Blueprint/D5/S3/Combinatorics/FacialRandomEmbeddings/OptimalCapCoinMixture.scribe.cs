using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;
internal sealed class OptimalCapCoinMixtureDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact optimal coin mixture for the physical capped sector",
        H("Exact optimal coin mixture for the physical capped sector"), Blocks(
            Describe.Lean(DescribeId.Create("capped-coin-odds-tangent"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/OptimalCapCoinMixture.odds_tangent_support"),
                H("A tangent in binomial odds becomes a probability witness"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The formula supplies a single linear inequality shared by every binomial component and hence its mixtures."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("capped-coin-optimal-projection"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/OptimalCapCoinMixture.projection_exact"),
                H("Matching active and one-count masses attains the dual bound"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The matching two-atom mixture minimizes total variation. The physical cap normalization and positive polynomial tangent are attached by the written argument."))), DescribeRole.Theorem))));
}
