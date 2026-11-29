using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory;

internal sealed class ChainOmissionsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Coordinated omissions along a chain",
        H("Coordinated omissions along a chain"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("select-disjoint-occurrence-intervals"),
                DeclarationHandle.Create("D5/S3/Topology/StableCategory/ChainOmissions.exists_omissions"),
                H("Select disjoint omission intervals with three choices and two exclusions"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/trureturing2026trianglefreedualblocks")),
                Blocks(Paragraph(Text("At the first unserved saturated block, a strict cardinal inequality leaves a candidate allowed at the next distinguished block. Its occurrence interval ends at or before that block and can serve another saturated block at its endpoint. Induct from the following index to get disjoint intervals, unique acceptable omissions at saturated blocks, and avoidance at sensitive blocks."))),
                DescribeRole.Theorem))));
}
