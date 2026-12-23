using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Matroids.Polymatroids;

internal sealed class PartitionCountExchangeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Matroids/Polymatroids/PartitionCountExchange.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Integral polymatroid bases admit reciprocal unit transfers. Counting matroid basis elements within parts gives exactly the integral bases of the associated partition rank.",
        H("Symmetric exchange of integral partition counts"),
        Blocks(
            Result("partition-count-symmetric-exchange", "symmetric_exchange",
                "Symmetric exchange of integral bases",
                "For a normalized monotone submodular integer rank on a finite label set, take two nonnegative integer bases and a label where the first has a surplus over the second. There is a deficit label such that transferring one unit from the surplus to the deficit in the first base, and in the opposite direction in the second, preserves both base conditions."),
            Result("partition-count-projection", "groupedCount_isIntegralBase",
                "Projection of a matroid basis",
                "Given a matroid on a finite type and a map to a finite label set, count basis elements in each fiber. These counts satisfy the rank inequalities given by the matroid ranks of unions of fibers, with equality for the full label set."),
            Result("partition-count-realization", "exists_base_groupedCount",
                "Realization of integral partition counts",
                "Every integral base of the partition rank is realized by a matroid basis with those counts. Rado's independent-transversal criterion supplies a distinct representative for each unit of demand in each fiber. Total rank equality makes the resulting independent set a basis."),
            Result("partition-count-refined-singleton", "refined_singleton_exchange",
                "Exchange after splitting off a singleton",
                "Take an omitting basis and a retaining basis for an element forced in every realization of the retaining basis's original counts. Split the element into its own part. Symmetric exchange yields a label different from the original label of the element and realizes reciprocal transfers in the original counts. The new basis for the omitting counts retains the element, and the new basis for the retaining counts omits it.")),
        []));

    private static DocumentBlock Result(string id, string declaration, string title, string prose) =>
        Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create(Prefix + declaration),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))),
            DescribeRole.Theorem);
}
