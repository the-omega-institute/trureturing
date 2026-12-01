using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory;

internal sealed class AmbientMarkSupportDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Contraction through categorical induced subcomplexes",
        H("Contraction through categorical induced subcomplexes"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("categorical-supports-contract-reduced-mark-unions"),
                DeclarationHandle.Create("D5/S3/Topology/StableCategory/AmbientMarkSupport.categorical_aboveMarks_of_hitting_supports"),
                H("Categorical induced subcomplexes contract reduced mark unions"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/trureturing2026trianglefreedualblocks")),
                Blocks(Paragraph(Text("Intersect each reduced union with the support selected for its component. This gives an order map into the corresponding categorical induced subcomplex. The contractions on distinct components can be assembled because comparable faces carry the same component label."))),
                DescribeRole.Theorem))));
}
