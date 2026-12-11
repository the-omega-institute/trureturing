using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan;

internal sealed class SourceMatricesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/SourceMatrices.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact source matrices", H("The exact source matrices"),
        Blocks(
            Describe.Lean(DescribeId.Create("psl2-jordan-b-q"),
                DeclarationHandle.Create(Prefix + "B_q"), H("The literal projective permutation sum"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For the usual column action Φ(g)eₓ = e_{g·x}, sum Φ(g) tensor Φ(k) over the set of connections (g,k). This realizes the defining Section 3.1 operator."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-b-q-mulvec"),
                DeclarationHandle.Create(Prefix + "B_q_mulVec"), H("Inverse pullback on columns"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The value at (x,y) is the sum of f(g⁻¹·x,k⁻¹·y) over the distinct connections (g,k)."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-forward-apply"),
                DeclarationHandle.Create(Prefix + "forward_apply"), H("Forward pullback for the transpose"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For B_q transposed, the value at (x,y) is the sum of f(g·x,k·y) over the same set."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-column-intertwines-swap"),
                DeclarationHandle.Create(Prefix + "column_intertwines_swap"), H("Coordinate swap"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The map (g,k) to (k⁻¹,g⁻¹) sends the first family to itself and exchanges the other two. Reindexing by this map gives the intertwiner between the transpose and column conventions."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-orbitpullback-intertwines"),
                DeclarationHandle.Create(Prefix + "orbitPullback_intertwines"), H("The exact Cayley adjacency"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At a vertex u, the outgoing sum is over targets v = cu, as required by the source arc condition vu⁻¹ ∈ C. Pullback along the componentwise projective orbit map carries the transpose action into this adjacency action."))),
                DescribeRole.Theorem)),
        []));
}
