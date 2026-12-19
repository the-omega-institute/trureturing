using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;
internal sealed class OptimalCapCoinMixtureDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact optimal coin mixture for the physical capped sector",
        H("Exact optimal coin mixture for the physical capped sector"), Blocks(
            Describe.Lean(DescribeId.Create("capped-coin-odds-tangent"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/OptimalCapCoinMixture.odds_tangent_support"),
                H("A tangent in binomial odds becomes a probability witness"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For positive tangent slope and nonnegative odds coefficients the formula transforms the polynomial tangent into a count inequality."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("capped-coin-optimal-projection"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/OptimalCapCoinMixture.projection_exact"),
                H("Matching active and one-count masses attains the dual bound"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Given a supporting count inequality with coefficients in [0,1] and an attaining vector matching the target active and one-count masses, the target deficit distance has the displayed exact minimum. Existence of those coefficients and the optimizer for the specified target remains written."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("capped-finite-odds-support"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/OptimalCapCoinMixture.finite_odds_support"),
                H("The binomial odds polynomial supplies a common supporting inequality"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For m ≥ 3, nonnegative base odds with positive polynomial slope, and any finite mixture of nonnegative odds, the finite binomial-coefficient sum and its tangent yield the shared count constraint. The finite proof leaves endpoint probability and Borel-mixture attachment to the written argument."))), DescribeRole.Theorem))));
}
