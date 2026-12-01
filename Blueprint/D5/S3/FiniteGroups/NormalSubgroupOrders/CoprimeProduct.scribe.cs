using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.NormalSubgroupOrders;

internal sealed class CoprimeProductDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Subgroup projections recover their orders in a coprime product.",
        H("Property D and Coprime Products"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("coprime-projection-orders"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/NormalSubgroupOrders/CoprimeProduct.coprime_projection_orders"),
                H("Orders of the projections"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/FiniteGroups/das2026propertyd")),
                Blocks(Paragraph(Text("The subgroup equivalence for coprime products expresses each subgroup as the product of its projections. A gcd with either ambient factor order recovers the corresponding projection order."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("property-d-prod-iff"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/NormalSubgroupOrders/CoprimeProduct.propertyD_prod_iff"),
                H("Property D for the product"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/FiniteGroups/das2026propertyd")),
                Blocks(Paragraph(Text("Projection sends normal subgroups to normal subgroups. Equality of total order yields equality of the projection orders. Conversely, taking the product with the entire other factor tests property D for each factor."))),
                DescribeRole.Theorem))));
}
