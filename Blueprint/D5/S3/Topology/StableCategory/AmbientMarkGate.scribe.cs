using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory;

internal sealed class AmbientMarkGateDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Contraction through ambient faces meeting the marks",
        H("Contraction through ambient faces meeting the marks"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("ambient-faces-contract-the-reduced-union-map"),
                DeclarationHandle.Create("D5/S3/Topology/StableCategory/AmbientMarkGate.categorical_aboveMarks_of_hitting_faces"),
                H("Ambient faces meeting the unions give a categorical region"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/trureturing2026trianglefreedualblocks")),
                Blocks(Paragraph(Text("Transport the nerve fence through the union map. Intersect each resulting union with the ambient face selected for its component. The intersection is a common lower face and lets that component contract to the selected face."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("dominated-marks-can-be-deleted-after-an-earlier-fence"),
                DeclarationHandle.Create("D5/S3/Topology/StableCategory/AmbientMarkGate.extend_fence_of_dominated"),
                H("Dominated marks can be deleted after an earlier fence"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/trureturing2026trianglefreedualblocks")),
                Blocks(Paragraph(Text("On the current image, adjoin the dominating vertex on each face containing the dominated one, then remove the dominated vertex. Both rows are monotone and the new image uses one fewer permitted vertex."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("three-block-deletions-leave-a-cycle-met-by-an-ambient-facet"),
                DeclarationHandle.Create("D5/S3/Topology/StableCategory/AmbientMarkGate.three_block_nerve_certificate"),
                H("The three-block incidence certificate leaves a cycle"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/trureturing2026trianglefreedualblocks")),
                Blocks(Paragraph(Text("Compute the cofacets on the listed marks. The twelve indicated deletions preserve domination in their successive induced nerves. The reduced nerve has a triangle boundary and isolated marks, with a single ambient facet meeting each of the three remaining cycle marks."))),
                DescribeRole.Theorem))));
}
