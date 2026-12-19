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
                Blocks(Paragraph(Text("Given a supporting count inequality with coefficients in [0,1] and a feasible vector on the supporting line matching the target active and one-count masses with its two-count mass at most the target, the target deficit distance has the displayed exact minimum. Existence of those coefficients and the optimizer for the specified target remains written."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("capped-finite-odds-support"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/OptimalCapCoinMixture.finite_odds_support"),
                H("The binomial odds polynomial supplies a common supporting inequality"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For m ≥ 3, nonnegative base odds with positive polynomial slope, and any finite mixture of nonnegative odds, the finite binomial-coefficient sum and its tangent yield the shared count constraint. The finite proof leaves endpoint probability and Borel-mixture attachment to the written argument."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("capped-finite-odds-optimum"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/OptimalCapCoinMixture.finite_odds_optimum"),
                H("A feasible odds root supplies an attained finite-mixture optimum"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For m ≥ 3, positive odds z₀ and nonnegative one-count mass a, assume H(z₀)a = a+b, where H is the active-odds polynomial. Assume a fits under the coin's single-count probability, the polynomial slope is positive, the two rescaled supporting coefficients u and v lie in [0,1], and the candidate two-count mass is at most b. The minimum count deficit is b−(m−1)z₀a/2. The attaining mixture puts weight a divided by the coin's one-count probability on z₀ and the remaining weight on the zero coin. Establishing these input inequalities for the original target remains written."))), DescribeRole.Theorem))));
}
