using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances.SixAdjacency;

internal sealed class FourPackingDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Distances/SixAdjacency/FourPacking.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Composition and pair counts for four-point packings.",
        H("Composition and pair counts for four-point packings"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("six-adjacency-packing-layer"),
                DeclarationHandle.Create(Owner + "layer"),
                H("A layer of the packing"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a finite commutative ring in which two is invertible, fill four groups with transported "
                    + "copies of a given packing, and add the transversal blocks between the groups."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("six-adjacency-uncovered-pair-count"),
                DeclarationHandle.Create(Owner + "uncovered_add_covered"),
                H("Counting all unordered pairs"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "In a finite carrier, the number of uncovered unordered pairs plus six times the number of "
                    + "blocks equals the total unordered pair count. The six pairs in each block are disjoint from "
                    + "the six pairs of every other block."))),
                DescribeRole.Theorem)),
        []));
}
