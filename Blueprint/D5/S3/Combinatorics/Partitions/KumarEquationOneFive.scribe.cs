using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions;

internal sealed class KumarEquationOneFiveDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Partitions/KumarEquationOneFive.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/kumar2020pbinomial");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A weight-preserving bijection gives the purely combinatorial proof sought after Kumar's Theorem 1.10.",
        H("A combinatorial proof of Kumar's Gaussian binomial identity"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("paper-binomial"),
                DeclarationHandle.Create(Owner + "paperBinomial"),
                H("The Gaussian product quotient"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Definition 1.6 on page 3 of arXiv:1912.10725v2 gives the product of the descending factors p^n − 1 through p^(n−k+1) − 1 divided by the product of p^i − 1 for i from 1 to k. The empty product gives one at k = 0, and the coefficient is zero at k > n."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("printed-partition"),
                DeclarationHandle.Create(Owner + "PrintedPartition"),
                H("The partitions in equation (1.5)"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Theorem 1.10 on page 5 indexes the sum by lists of positive weakly decreasing parts with sum n + 1 and first part s = k + 1. A following zero supplies the final adjacent pair."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("result"),
                DeclarationHandle.Create(Owner + "result"),
                H("The weighted bijection and its evaluation at primes"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "For every 0 ≤ k ≤ n and prime p, the theorem gives an equivalence with both inverse laws from the (n−k) × k rectangle diagrams to the decorated partitions in equation (1.5), together with pointwise area preservation and the exact rational product-quotient identity.")),
                    Paragraph(Text(
                        "At a transition from c to d, the decoration has height c−d and width s−c, and the weight adds its area and the offset (s−c)d. At zero remaining sum the upper rectangle survives as the final decoration of height c and width s−c. The inverse first reconstructs the tail, then undoes the local interleaving and Durfee cut.")),
                    Paragraph(Text(
                        "Summing by partition gives the factor X^((s−c)d) times the Gaussian polynomial with upper index s−d and lower index s−c. The final pair is (c, 0), and all later zero pairs contribute one. Evaluation at p gives the quotient in Definition 1.6.")),
                    Paragraph(Text(
                        "Page 6 identifies the purely combinatorial proof as missing. Schilling and Warnaar's earlier polynomial antecedent follows from their recurrence proof of the supernomial symmetry and their Durfee models. Publication priority for the explicit rectangle-to-decorated-chain map remains unresolved."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("kumar-2020-gaussian-binomial-combinatorial-proof"),
                    ResolutionKind.Proved))),
        []));
}
