using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.QuantitativeFillings;

internal sealed class IndexedCoverDocument : IScribeDocumentDefinition
{
    private static AssessedProvenance Source => AssessedProvenance.FromLiterature(
        LibraryNoteRef.Create("D5/L/Topology/diksteinoppenheimvalentinerbranth2026cosystolic"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Common-vertex indexed nerve and canonical lifts", H("Common-vertex indexed nerve and canonical lifts"),
        Blocks(Describe.Lean(DescribeId.Create("indexedcover-lifted-triangle"),
                DeclarationHandle.Create("D5/S3/Topology/QuantitativeFillings/IndexedCover.lifted_triangle"),
                H("An actual nerve triangle has a counted source simulation"), StatementSource.WithoutFormula(), Source,
                Blocks(Paragraph(Text("The nerve keeps every member index, including indices whose subcomplexes happen to coincide. A face has one common source vertex. Pairwise points are chosen from the unordered two-element finite face, giving symmetric choices and strictly reversed lifts. Center-to-intersection paths lie in the actual members. For each actual nerve triangle, pair-intersection paths to a common source vertex supply the three-short-loop construction, yielding a relative simulation with at most 3 R triangles. No finiteness or connectedness is assumed."))), DescribeRole.Theorem))));
}
