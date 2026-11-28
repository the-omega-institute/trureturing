using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory;

internal sealed class ConeAbsorptionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact categorical covers by contraction into a cone",
        H("Exact categorical covers by contraction into a cone"),
        Blocks(Describe.Lean(
            DescribeId.Create("cone-absorption-exact-two-cover"),
            DeclarationHandle.Create("D5/S3/Topology/StableCategory/ConeAbsorption.cone_absorption_exact_two_cover"),
            H("A relative contraction into the exclusive base preserves both old intersections"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/Topology/mosqueraloistanaka2026stablecategory")),
            Blocks(Paragraph(Text("The first colour trims each coned face that meets its trace into that trace. The second retained region deforms into the exclusive base by an order fence fixing that base. Extend the fence by the identity on its cone and contract the image at the apex. After two ordinary subdivisions the two categorical lower sets cover and have both prescribed old intersections."))),
            DescribeRole.Theorem))));
}
