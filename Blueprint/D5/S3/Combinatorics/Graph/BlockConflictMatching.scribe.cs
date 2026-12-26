using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph;

internal sealed class BlockConflictMatchingDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/BlockConflictMatching.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A matching bounds the sum of vertex-cover sizes over an indexed family of induced subgraphs. For columns that pair rows by fixed-point-free involutions, even true support makes any violation produce two disjoint conflict edges.",
        H("Matching Incidences in Block Conflict Graphs"),
        Blocks(
            Describe.Lean(DescribeId.Create("block-conflict-edge-packing"),
                DeclarationHandle.Create(Owner + "EdgePacking"), H("Disjoint edges"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every index chooses an adjacent ordered pair. The two endpoint maps are injective and their images are disjoint."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("block-conflict-edge-incidence"),
                DeclarationHandle.Create(Owner + "incidence"), H("Co-occurrences"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Count the block indices containing both endpoints. Two indices can represent the same block."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("block-conflict-present-edges"),
                DeclarationHandle.Create(Owner + "present"), H("Packed edges in a block"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Retain the indices for which both endpoints belong to the block."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("block-conflict-incidence-bound"),
                DeclarationHandle.Create(Owner + "incidence_bound"), H("Sharp incidence bound for a matching"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("In each block, a vertex cover contains at least one endpoint of every retained edge. Choosing such an endpoint gives an injection into the cover. Summing over blocks and interchanging the two finite counts gives the incidence lower bound.")),
                    Paragraph(Text("If all graph edges belong to the packing, one selected endpoint per retained edge covers the induced graph. Endpoint injectivity gives equality. If every distinct pair appears in the same number of blocks, the lower bound is that number times the size of the packing."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("block-conflict-involution-graph"),
                DeclarationHandle.Create(Owner + "involutionGraph"), H("Disagreeing pairs across columns"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An edge records a pair with different truth values in at least one column. Several columns can give the same edge."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("block-conflict-two-disjoint-pairs"),
                DeclarationHandle.Create(Owner + "exists_two_conflicts"), H("Even true support forces two conflicts"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("In a violating column, the rows labeled true split into pairs where both endpoints are true and single true endpoints of mixed pairs. The first part is even by the fixed-point-free involution, so the second part is even as well.")),
                    Paragraph(Text("A violation makes the second part nonempty. Two distinct true endpoints from that part have different false partners and give the required packing. If each pair occurs in λ blocks, the two edges give a lower bound of 2λ on the sum of the cover sizes. Exactly two disjoint conflict edges suffice for equality, even when multiple columns give those same edges."))),
                DescribeRole.Theorem))));
}
