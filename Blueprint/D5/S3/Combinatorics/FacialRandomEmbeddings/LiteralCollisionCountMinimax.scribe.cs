using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;
internal sealed class LiteralCollisionCountMinimaxDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact common decoding of literal cap-count fibres",
        H("Exact common decoding of literal cap-count fibres"), Blocks(
            Describe.Lean(DescribeId.Create("literal-finite-primal-dual"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCollisionCountMinimax.exact_primal_dual"),
                H("Finite rational reconstruction has an attained exact primal-dual optimum"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A finite threshold pivot determines all non-tied row choices. A rational interpolation on tied rows balances the two errors without an optimization oracle."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("literal-uniform-factor"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCollisionCountMinimax.factor"),
                H("Exact count marginal times conditional row equals original uniform word mass"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Empty comparison fibres fall back to the physical row and have zero marginal weight. Every nonempty fibre is used with its actual cardinality."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("literal-count-minimax"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCollisionCountMinimax.literal_physical_count_minimax"),
                H("The actual pinned signed words admit an exact count-preserving common minimax decoder"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two normalized laws are the protected literal shortfall fibre and its collision-free subfibre. Their equal optimal reconstruction risks attain the finite weighted distance dual. This does not assert impossibility of sampling either law independently."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("literal-conditional-distance"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCollisionCountMinimax.literal_conditional_distance"),
                H("Shared cap-count rows have exact TV from their nested cardinalities"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a nonempty collision-free fibre, total variation is one minus its cardinality ratio inside the actual physical fibre. The sparse collision asymptotics are separate from these finite Lean statements."))), DescribeRole.Theorem))));
}
