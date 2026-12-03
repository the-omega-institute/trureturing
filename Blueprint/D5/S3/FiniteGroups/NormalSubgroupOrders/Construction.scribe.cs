using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.NormalSubgroupOrders;

internal sealed class ConstructionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A cyclic group acts on an abelian prime-power group with a central cyclic factor.",
        H("The Prime-Power Semidirect Product"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("classify-normal"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/NormalSubgroupOrders/Construction.classify_normal"),
                H("Classification of the normal subgroups"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every normal subgroup has a p-layer and one subgroup from each cyclic factor. If its projection onto the acting group is surjective, the displacement of a lift of the generator fills the first factor."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("normal-coordinates-realized"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/NormalSubgroupOrders/Construction.normal_coordinates_realized"),
                H("Realization of the normal subgroup coordinates"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Conversely, the coordinate conditions define a subgroup. A proper subgroup of the cyclic acting group lies in the order-q action kernel. When the acting coordinate is the entire group, the condition i = 0 gives the full first factor. In both cases the conjugation criterion proves normality."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("extension-property-d"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/NormalSubgroupOrders/Construction.extension_propertyD"),
                H("Property D in the split extension"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The sizes of the independent coordinates give the order p^(f(k-i)+t) q^j. Since t is at most r and r is less than f, the order determines i, t, and j. Each cyclic group has a unique subgroup of a given order."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exists-group-of-layer-action"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/NormalSubgroupOrders/Construction.exists_group_of_layer_action"),
                H("Realization with the coprime factor"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The order-q action supplies noncommuting elements. For any m coprime to the two-prime part, m is positive because q divides that part. Appending the cyclic group of order m preserves property D."))),
                DescribeRole.Theorem))));
}
