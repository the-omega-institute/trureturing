using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CubicGraphs;

internal sealed class PetersenReplacementDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/CubicGraphs/PetersenReplacement.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphMatchings/macajovamazak2026covering");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact three-matching coverage of one-part Petersen replacements",
        H("Exact three-matching coverage of one-part Petersen replacements"),
        Blocks(
            Paragraph(Text("Agarský's thesis, §4.1, uses the circular ladder and vertex-deleted Petersen block. Restricting replacements to a single part permits the odd-block count. The denominator and the attaining triple are on the same native graph.")),
            Describe.Lean(DescribeId.Create("card-vertices"), DeclarationHandle.Create(Owner + "card_vertices"),
                H("Order of a one-part replacement"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For arbitrary finite parts X and Y, the order is card Y + card X + 8a, where a is the number of selected fibers. Selected fibers have nine vertices and the other fibers have one."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exact-ratio"), DeclarationHandle.Create(Owner + "exact_ratio"),
                H("Maximum coverage of the replacement"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The three-matching union has at most 3t + 9a edges for every triple, and a triple of perfect matchings attains this count. The graph has 3t + 12a edges. Thus the maximum ratio is (t + 3a)/(t + 4a) for every finite part size, selection, and assignment of the three ports. Total rational division gives zero when the graph is empty. Charge edges to their unique replaceable fiber, use the odd-block crossing result, restore the Petersen root, and lift the three base matching classes simultaneously."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cubic"), DeclarationHandle.Create(Owner + "cubic"),
                H("Cubic replacement"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The disjoint, bijective matching classes on the base and the three distinct Petersen ports give every vertex degree three, for all selections and port assignments."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("endpoint-val-of-mem"), DeclarationHandle.Create(Owner + "endpoint_val_of_mem"),
                H("Port labels of selected fibers"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("When a fiber is selected, its indexed endpoint has the assigned Petersen port label."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("adj-external"), DeclarationHandle.Create(Owner + "adj_external"),
                H("External adjacency in a replacement"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("An edge joins an outside vertex and a fiber vertex exactly when they are the endpoints of one indexed base edge."))),
                DescribeRole.Theorem)), []));
}
