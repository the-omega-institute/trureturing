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
                Blocks(Paragraph(Text("The nerve keeps every member index, including indices whose subcomplexes happen to coincide. A face has one common source vertex. Pairwise points are chosen from the unordered pair of indices, which is a singleton when the indices agree. This gives symmetric choices and strictly reversed lifts. Nonempty members admit intrinsic paths of length at most D1, their pair intersections admit intrinsic paths of length at most D2, and supported member loops up to length 2 D1 + 2 D2 + 1 admit ambient contractions costing at most R genuine triangles.")),
                    Paragraph(Text("Center-to-intersection paths lie in the actual members. For each actual nerve face on three indices, pair-intersection paths to a common source vertex supply the three-short-loop construction. The first two lifted edges deform to the third with at most 3 R triangles, including repeated-index cases. No global finiteness or connectedness is assumed."))), DescribeRole.Theorem))));
}
