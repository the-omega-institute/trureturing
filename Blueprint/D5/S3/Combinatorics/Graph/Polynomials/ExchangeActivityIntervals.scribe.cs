using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Polynomials;

internal sealed class ExchangeActivityIntervalsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Polynomials/ExchangeActivityIntervals.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Reciprocal unit exchange controls nearest centers and activity intervals in finite families of integer vectors.",
        H("Activity intervals under reciprocal exchange"),
        Blocks(
            DescribeResult("exchange-interval-nearest", "isNearest_of_mem_interval", "An interval center is nearest",
                "In a symmetric-exchange family, a lattice point in the activity interval of a member "
                + "has that member as a nearest center in Manhattan distance. An improving exchange "
                + "would violate activity at the later of the two changed labels."),
            DescribeResult("exchange-ordered-prefix", "orderedLabels_split_of_rank_agreement", "A common ordered prefix",
                "If the same labels lie at or below the cutoff in both rank embeddings and their ranks agree, "
                + "the two sorted label lists start with the same list of those labels."),
            DescribeResult("exchange-nearest-interval-existence", "exists_nearest_mem_interval", "An interval contains each target",
                "For a finite nonempty symmetric-exchange family, suppose the order assignment "
                + "has the common-prefix transfer property. Every lattice point lies in an "
                + "activity interval of a nearest member. A signed lexicographic maximum among "
                + "the nearest members gives a center."),
            DescribeResult("exchange-fixed-order-partition", "existsUnique_mem_interval_fixed_order", "The fixed-order partition",
                "For a finite nonempty symmetric-exchange family and a fixed order of coordinates, "
                + "each lattice point lies in the activity interval of exactly one member."),
            DescribeResult("exchange-prefix-interval-disjointness", "intervals_disjoint_of_prefix_transfer",
                "Reciprocal transfers force disjoint intervals",
                "Suppose two members of a symmetric-exchange family admit opposite transfers "
                + "between an earlier common-prefix label and a coordinate on which they differ. "
                + "Their activity intervals are disjoint."))));

    private static DocumentBlock DescribeResult(string id, string declaration, string title, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
