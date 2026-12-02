using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra;

internal sealed class SpnExactSupportDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/LinearAlgebra/SpnExactSupport";
    private const string Digest = "Relate exact matrix graph realization to the weak-support SPN graph property.";
    private static readonly LibraryNoteRef HogbenShakedMonderer =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/hogbenshakedmonderer2019spngraphs");
    private static readonly LibraryNoteRef ShakedMonderer =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/shakedmonderer2016spngraphs");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, Digest, "evidence-not-specified-by-formal-manifest"),
        H("Exact matrix realization of SPN graphs"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("spn-exact-graph-realization"),
                DeclarationHandle.Create(Module + ".ExactSupportedOn"),
                H("Exact matrix graph"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(HogbenShakedMonderer),
                Blocks(Paragraph(Text("At distinct vertices, a matrix entry is nonzero exactly when the vertices are adjacent. Both positive and negative off-diagonal entries are allowed. The diagonal is unrestricted by the graph. This is the realization convention on p. 376. The Lean predicate tests the pattern on any real matrix. Copositivity of a realization supplies symmetry."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("spn-graph-exact-support-equivalence"),
                DeclarationHandle.Create(Module + ".spnGraph_iff_exactSupportedOn"),
                H("Equivalence of graph support conventions"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(ShakedMonderer),
                Blocks(
                    Paragraph(Text("Exact graph realization implies weak graph support. Conversely, start with any real copositive matrix with weak graph support and add a positive multiple of the graph's symmetric zero-one adjacency matrix. Copositivity is preserved. Take the multiple smaller than the minimum of one and the magnitudes of all negative entries, so existing negative edge entries cannot be cancelled. Edges with zero entries become positive. The bound exists also for empty matrices and matrices without negative entries.")),
                    Paragraph(Text("The perturbed matrices realize the graph exactly and are SPN under the exact-realization hypothesis. Their continuous limit at parameter zero is SPN by closedness. The equivalent predicates follow from the support-extension argument of Lemma 4.2. Both predicates permit unrestricted support for each summand in an SPN decomposition."))),
                DescribeRole.Theorem))));
}
