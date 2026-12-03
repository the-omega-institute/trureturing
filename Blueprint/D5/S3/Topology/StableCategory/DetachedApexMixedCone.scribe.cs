using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory;

internal sealed class DetachedApexMixedConeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A relative cover with separated apex flags",
        H("A relative cover with separated apex flags"),
        Blocks(Describe.Lean(
            DescribeId.Create("detached-apex-inherited-exact-two-cover"),
            DeclarationHandle.Create("D5/S3/Topology/StableCategory/DetachedApexMixedCone.detached_apex_exact_two_cover_of_adjoined_maximum"),
            H("Separating apex flags preserves both old intersections"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/Topology/mosqueraloistanaka2026stablecategory")),
            Blocks(Paragraph(Text("Assume the union of the first old region and the actual subdivided horn is categorical in the ambient poset. Erasing the apex on all other coned faces gives a categorical point region on that side. After two ordinary subdivisions, the flags meeting the apex have no comparisons to the second retained region's flags. The two parts contract independently in the second colour. The lower cover has the two prescribed old intersections."))),
            DescribeRole.Theorem))));
}
