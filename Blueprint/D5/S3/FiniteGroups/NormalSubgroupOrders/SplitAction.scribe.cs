using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.NormalSubgroupOrders;

internal sealed class SplitActionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The fixed-point-free action splits normal subgroup coordinates.",
        H("Normal Coordinates in the Split Extension"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("normal-coordinates"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/NormalSubgroupOrders/SplitAction.normal_coordinates"),
                H("Independent coordinates"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A commutator with a fixed-point-free acting element isolates a displacement in the first factor. Finiteness makes the displacement bijective on the intersection with that factor. This recovers the first coordinate. The remaining two coordinates split by coprimality."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("normal-of-coordinates"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/NormalSubgroupOrders/SplitAction.normal_of_coordinates"),
                H("Normality from coordinates"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The conjugation formula preserves central and acting coordinates. Normality follows from invariance of the first coordinate and containment of the displacements from the chosen acting subgroup."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("card-of-coordinates"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/NormalSubgroupOrders/SplitAction.card_of_coordinates"),
                H("Order of a subgroup in coordinates"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The three coordinate membership conditions give a bijection with the product of the three subgroup types."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("recover-exponents"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/NormalSubgroupOrders/SplitAction.recover_exponents"),
                H("Recovery of the exponents"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The p and q valuations recover the p exponent and the q exponent. The remainder modulo f recovers the central p exponent, and the remaining multiple of f recovers the layer index."))),
                DescribeRole.Theorem))));
}
