using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Polynomials.Mizukai;

internal sealed class GraphCertificatesDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Polynomials/Mizukai/GraphCertificates.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphMetrics/mizukai2026negami");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Edge subsets, spanning rank and triangle products for the two Negami witnesses.",
        H("Graph certificates for the two Negami witnesses"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("mizukai-negami-state-sum"),
                DeclarationHandle.Create(Owner + "graphNegami"),
                H("The actual-edge state sum"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Each state is a subset of the graph's edge set on the original seven "
                    + "vertices. Its monomial uses exponents given by the number of spanning "
                    + "components, the subset size and the size of its edge complement."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mizukai-graph-certificate"),
                DeclarationHandle.Create(Owner + "TriangleCertificate"),
                H("Spanning ranks and triangle products"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Merging the endpoint blocks of selected edges gives precisely the "
                    + "connected-component partition. The rank is seven minus the block count. "
                    + "The certificate characterizes rank-two subsets of size three, checks "
                    + "rank addition when an outside edge is adjoined, and proves injectivity "
                    + "of the resulting four-edge union among these products."))),
                DescribeRole.Definition)), []));
}
