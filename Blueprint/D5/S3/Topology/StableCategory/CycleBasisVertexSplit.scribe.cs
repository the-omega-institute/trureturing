using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory;

internal sealed class CycleBasisVertexSplitDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Lifting a binary cycle basis through a vertex splitting",
        H("Lifting a binary cycle basis through a vertex splitting"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("binary-cycle-basis-detects-vertex-splitting"),
                DeclarationHandle.Create("D5/S3/Topology/StableCategory/CycleBasisVertexSplit.injective_of_binary_cycle_basis_lifts"),
                H("A lifted binary cycle basis forces vertex injectivity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/mosqueraloistanaka2026stablecategory")),
                Blocks(Paragraph(Text("The edge bijection preserves linear independence of the lifted basis. Hence the connected split graph has at least the original cycle rank. Computing both ranks from the edge and vertex counts forces equality of vertex counts and then injectivity. In a facet-dual block, splitting a facet into the components of its local overlap graph preserves every chosen triangle link cycle. This gives local overlap connectivity under the geometric hypotheses proved in the Library."))),
                DescribeRole.Theorem))));
}
