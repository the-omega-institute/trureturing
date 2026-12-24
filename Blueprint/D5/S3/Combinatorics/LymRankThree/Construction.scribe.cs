using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.LymRankThree;

internal sealed class LymRankThreeConstructionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/LymRankThree/Construction";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module,
            "The balanced tripartite maximal antichain supplies the finite upper bound.",
            "unbounded-symbolic-proof"),
        H("A balanced tripartite maximal antichain"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("balanced-family"),
                DeclarationHandle.Create(Module + ".balancedFamily"),
                H("Pairs within parts and transversal triples"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For index n, split n + 1 vertices into parts of sizes ⌊n/2⌋, ⌊(n + 1)/2⌋ and one. Select"
                        + " pairs within either large part and triples with one vertex from each part."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("balanced-maximality"),
                DeclarationHandle.Create(Module + ".balancedFamily_rankThreeMaximal"),
                H("Maximality of the construction"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For n ≥ 2 both large parts are nonempty. A transversal triple contains no selected pair."
                        + " Every subset either contains a pair within a large part or meets each part at most once"
                        + " and extends to a transversal triple."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("balanced-weight-bound"),
                DeclarationHandle.Create(Module + ".balancedFamily_lymWeight_le"),
                H("Finite upper bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For n ≥ 2 the construction on n + 1 vertices has weight at most 1/2 + 3/(n − 1). If the"
                        + " two large parts have sizes a and b, the pair and triple counts are the sum of the two"
                        + " binomial coefficients a choose 2 and b choose 2, and the product ab, respectively. The"
                        + " pair contribution is at most 1/2 and the triple contribution is at most 3/(n − 1)."))),
                DescribeRole.Theorem))));
}
