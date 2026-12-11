using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan;

internal sealed class LinearAlgebraDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/LinearAlgebra.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rank drop and transport", H("Rank drop and transport"),
        Blocks(
            Describe.Lean(DescribeId.Create("psl2-jordan-jordan-tops-of-two-copy-block"),
                DeclarationHandle.Create(Prefix + "jordan_tops_of_two_copy_block"), H("The square-zero block"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The block with rows (d, dε) and (−dε, −d) has square zero when ε² = 1. If d is nonzero, its restriction to the first copy is injective, so each basis of that copy gives independent zero Jordan chains."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-finrank-add-matrix-rank-sq-le"),
                DeclarationHandle.Create(Prefix + "finrank_add_matrix_rank_sq_le"), H("Rank drop from chain bottoms"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The chain bottoms lie in the image of the matrix and in its kernel. Rank-nullity on the restriction to the image gives the rank of the square plus the dimension of the chain parameter space as a lower bound on the rank."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-zero-chain-family-through-injective-intertwiner"),
                DeclarationHandle.Create(Prefix + "zero_chain_family_through_injective_intertwiner"), H("Transport of zero chains"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A linear injection intertwining two operators sends chain tops to chain tops and preserves independence of their images."))),
                DescribeRole.Theorem)),
        []));
}
