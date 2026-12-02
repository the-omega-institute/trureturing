using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory;

internal sealed class MarkCofaceNerveDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Categorical covers from a nerve of marked faces",
        H("Categorical covers from a nerve of marked faces"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("nerve-faces-share-an-ambient-facet"),
                DeclarationHandle.Create("D5/S3/Topology/StableCategory/MarkCofaceNerve.mem_cofacetNerve_iff_common_cofacet"),
                H("A nerve face has a common ambient facet"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/trureturing2026trianglefreedualblocks")),
                Blocks(Paragraph(Text("Taking the union of the marked faces gives a common upper face. Finiteness lets that face extend to a maximal one, and downward closure gives the reverse implication."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("nerve-components-give-a-two-cover"),
                DeclarationHandle.Create("D5/S3/Topology/StableCategory/MarkCofaceNerve.hasCategoricalCover_double_subdivision_of_nerve"),
                H("A fence to discrete nerve representatives gives a two-cover"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/trureturing2026trianglefreedualblocks")),
                Blocks(Paragraph(Text("Send an ambient face containing a mark to the family of all marks it contains. Their union is below the original face. The nerve fence transports through these maps, and the representative unions can move independently through the ambient space. With the categorical avoiding region this gives a lower two-cover after two ordinary subdivisions."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("the-ambient-union-map-detects-categoricity"),
                DeclarationHandle.Create("D5/S3/Topology/StableCategory/MarkCofaceNerve.categorical_aboveMarks_iff_unionMarks_nullhomotopic"),
                H("The ambient union map detects categoricity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/trureturing2026trianglefreedualblocks")),
                Blocks(Paragraph(Text("The union of a nerve face lies in the marked region. Conversely, the union of all marks below an ambient face is contained in that face. These two comparisons transfer contractions in both directions through the ambient face poset."))),
                DescribeRole.Theorem))));
}
