using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuantumBounds.Designs;

internal sealed class RetainedBlockLeverageDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/QuantumBounds/Designs/RetainedBlockLeverage.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Analysis/cohenmuscomusco2017ridgeleverage");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The squared projection energy in a query's own block is compared with its regularized total. Exact bounds retain the effect of keys outside the selected blocks.",
        H("Regularized block projection bounds"),
        Blocks(
            Describe.Lean(DescribeId.Create("retained-block-bound"),
                DeclarationHandle.Create(Owner + "retained_bound"), H("Omitted keys lower the retained sum"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Assign a finite family of real vectors to blocks in a finite-dimensional real inner product space. Each block score divides the squared projection sum of its query against its own keys by the query's squared norm plus the squared projection sum against all keys. The scores of any finite selection sum to at most d − (d − 1 + √(1 + m))²/(d + M), where d is the dimension, M the total squared key norm and m the omitted squared key norm. At the zero vector Lean's total division assigns the score zero.")),
                    Paragraph(Text("Diagonalize the identity plus the total key operator. Weighted Cauchy–Schwarz bounds each query score by the sum of the corresponding ridge leverage scores. The omitted diagonal coefficients lie between 1 and 1 + m and have sum d + m. A chord bound on their square roots followed by a second Cauchy–Schwarz step gives the correction term. The classical individual ridge score is Cohen, Musco and Musco's equation (6)."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("retained-block-full"),
                DeclarationHandle.Create(Owner + "full_bound"), H("Full-sum bounds and equality"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For n nonempty equal blocks of b unit keys with one unit query each, the full sum is at most the minimum of nbd/(nb+d) and nb/(1+b). Equality in either bound requires every key to be its own query or its negation. The dimension bound then requires the queries to form a unit-norm tight frame with frame constant n/d. The block-count bound requires the queries to be pairwise orthogonal. In each case the stated conditions also suffice.")),
                    Paragraph(Text("The inverse eigenweight sum bounds the full sum. Equality forces all regularized eigenweights to agree by a sum of weighted squares. It also forces each own-block energy to equal b. The second bound uses each block's numerator cap b and its own energy in the denominator. Equality there forces all other blocks to give zero projection. Real tight-frame existence and orthonormal families supply the respective attaining configurations."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("retained-block-majority"),
                DeclarationHandle.Create(Owner + "majority_count"), H("Count of scores above one half"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For unit keys in equal blocks and arbitrary queries, let a nonempty selection of r blocks have every score strictly above one half. Then r/2 is strictly below the retained bound with omitted mass (n − r)b, rb < d(2b − 1), and b > 1. In particular a single unit key per block cannot give a strict majority score.")),
                    Paragraph(Text("A strict score forces a nonzero query and a nonempty key index. Normalizing the query preserves the quotient. Sum the strict per-block comparisons over the selection. For the second bound, restrict the family to the selected blocks. This decreases each denominator, so the selected scores can only increase. Apply the dimension bound to that restricted family and cancel the positive block count."))),
                DescribeRole.Theorem)),
        []));
}
