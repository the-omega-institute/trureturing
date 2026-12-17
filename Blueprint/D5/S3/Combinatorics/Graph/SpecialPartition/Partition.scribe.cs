using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.SpecialPartition;

internal sealed class PartitionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/SpecialPartition/Partition.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Partition blocks with a common ambient distance bound",
        H("Special graph partitions"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("bounded-block"),
                DeclarationHandle.Create(Prefix + "BoundedBlock"),
                H("Bounded blocks"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Every pair in the block has extended distance at most d in the ambient graph. The "
                        + "witnessing walks may pass through vertices outside the block."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("good-equal"),
                DeclarationHandle.Create(Prefix + "GoodEqual"),
                H("Equal bounded blocks"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Every block of the finpartition has cardinality k and ambient extended distance at "
                        + "most d between any two of its vertices."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("special-sizes"),
                DeclarationHandle.Create(Prefix + "SpecialSizes"),
                H("Special block sizes"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For zero remainder modulo k, every block has size k. For positive remainder, one "
                        + "block has the remainder size and every other block has size k."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("is-special"),
                DeclarationHandle.Create(Prefix + "IsSpecial"),
                H("Special graphs"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For positive k and d, the whole finite vertex set admits a finpartition with the "
                        + "prescribed sizes and ambient distance bound."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("card-parts-eq-ceil-div"),
                DeclarationHandle.Create(Prefix + "card_parts_eq_ceilDiv"),
                H("Part count from division"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For positive k, summing the prescribed sizes over the blocks yields the ceiling of "
                        + "the vertex count divided by k."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("forcing-region"),
                DeclarationHandle.Create(Prefix + "ForcingRegion"),
                H("Forcing regions"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The tips lie inside the region, which lies inside the partitioned set. The region "
                        + "has k times as many vertices as tips. Distinct tips and every tip paired with an "
                        + "exterior vertex of the partitioned set have extended distance greater than d."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("forcing-region-exhaustion"),
                DeclarationHandle.Create(Prefix + "forcingRegion_exhaustion"),
                H("Forcing regions are exhausted by tip blocks"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Each tip occupies a separate full block contained in the region. Their total "
                        + "cardinality exhausts the region, so every block lies inside it or is disjoint from "
                        + "it."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("forcing-regions-decompose"),
                DeclarationHandle.Create(Prefix + "forcingRegions_decompose"),
                H("Decomposition by forcing regions"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For pairwise disjoint forcing regions, each full block lies in a unique region or "
                        + "in the complement of their union within the partitioned set. The restricted "
                        + "partitions satisfy GoodEqual and consist of the original blocks lying in their "
                        + "respective sets."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("good-equal-univ-iff-old"),
                DeclarationHandle.Create(Prefix + "goodEqual_univ_iff_old"),
                H("Extension criterion for partitions"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Assume the forcing regions and the old set form a disjoint cover and each region "
                        + "has a supplied GoodEqual partition. Restriction gives a GoodEqual partition of the "
                        + "old set from one of the whole graph, and adjoining the local partitions gives the "
                        + "converse."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("is-special-iff-good-equal-of-dvd"),
                DeclarationHandle.Create(Prefix + "isSpecial_iff_goodEqual_of_dvd"),
                H("Divisible order removes the remainder"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For positive k and d with k dividing the vertex count, a graph is special exactly "
                        + "when the full vertex set admits a GoodEqual partition."))),
                DescribeRole.Theorem))));
}
