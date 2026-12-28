using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability;

internal sealed class ExactCheckCapacityFourDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "ExactCheckCapacityFour",
        H("Four-round exact-check capacity and twisted optimizers"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("capacity-four"),
                DeclarationHandle.Create("D5/S0/Computability/ExactCheckCapacityFour.capacity_four"),
                H("Sharp four-data-round capacity twenty-five"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The existing public three-round capacity ten bounds each of five projected pattern fibres. Every row belongs to exactly two fibres, giving at most twenty-five rows. Concatenating two five-row blocks attains the bound in the fixed-action exact-check model with two closing pass-bit rounds."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("capacity-four-nonproduct"),
                DeclarationHandle.Create("D5/S0/Computability/ExactCheckCapacityFour.capacity_four_nonproduct"),
                H("A twisted twenty-five-row optimizer"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An explicit valid injective family of twenty-five rows has projection-cardinality product unequal to twenty-five for every two-pair partition of the four coordinates. Hence none of those partitions gives a Cartesian-product factorization."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("capacity-four-first-pattern-saturation"),
                DeclarationHandle.Create("D5/S0/Computability/ExactCheckCapacityFour.capacity_four_first_pattern_saturation"),
                H("Five first-coordinate fibres saturate"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In every compatible twenty-five-row family all five first-coordinate common-pattern fibres have exactly ten rows."))),
                DescribeRole.Theorem))));
}
