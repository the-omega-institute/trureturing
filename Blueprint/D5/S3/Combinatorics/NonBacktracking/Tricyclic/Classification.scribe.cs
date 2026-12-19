using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.NonBacktracking.Tricyclic;

internal sealed class ClassificationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/NonBacktracking/Tricyclic/Classification.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/lisunyang2026extremal");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "With excess degree four, the branch count is one through four and the edge count is the branch count plus two. The classification uses endpoint multisets with incidence and cut tests, and validity and distinctness certify the irredundant list of fifteen rows.",
        H("The fifteen tricyclic multigraph cores"),
        Blocks(
            Describe.Lean(DescribeId.Create("classified"),
                DeclarationHandle.Create(Prefix + "classified"), H("Exhaustion of sorted codes"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("All nondecreasing endpoint-code lists, including repeated codes, with the required length and core conditions are covered by a listed row up to vertex relabeling."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("classified-endpoints"),
                DeclarationHandle.Create(Prefix + "classified_endpoints"), H("Classification of endpoint lists"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A list of canonically oriented endpoint pairs in any list order satisfying the conditions has a listed row and a vertex permutation yielding the same edge multiset."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("listed-core-conditions"),
                DeclarationHandle.Create(Prefix + "listed_core_conditions"), H("Validity of the rows"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Every row satisfies the edge count, incidence and cut conditions."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("listed-cores-distinct"),
                DeclarationHandle.Create(Prefix + "listed_cores_distinct"), H("Distinctness of the rows"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A vertex relabeling preserving the multiset of listed edges forces the two row indices to coincide."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("endpoint-index-equiv"),
                DeclarationHandle.Create(Prefix + "endpoint_index_equiv"), H("Matching edge occurrences"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The counts of equal endpoint values give bijective fibers, which combine to a bijection of indices preserving all occurrences."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("classified-edge-equiv"),
                DeclarationHandle.Create(Prefix + "classified_edge_equiv"), H("Classification with indexed edges"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The endpoint classification returns an edge-index bijection as well as the vertex permutation."))), DescribeRole.Theorem))));
}
