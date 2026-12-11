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
                Blocks(Paragraph(Text("Let B be an endomorphism of a vector space over K and let j inject two copies of a vector space W into it. If B acts on the image of j by the block with rows (d,dε) and (−dε,−d), with d ≠ 0 and ε² = 1, then J from the first copy has B²J = 0 and BJ injective."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-finrank-add-matrix-rank-sq-le"),
                DeclarationHandle.Create(Prefix + "finrank_add_matrix_rank_sq_le"), H("Rank drop from chain bottoms"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a square matrix A over a field with a finite index type, let J be a linear map from a parameter space into the space of column vectors on that index type. If A²J = 0 and AJ is injective, the rank of A is at least the rank of A² plus the dimension of the parameter space. The bottoms lie in the kernel of the restriction to the image."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-zero-chain-family-through-injective-intertwiner"),
                DeclarationHandle.Create(Prefix + "zero_chain_family_through_injective_intertwiner"), H("Transport of zero chains"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For endomorphisms T and S of vector spaces over the same field, let L be a linear injection with SL = LT. If T²J = 0 and TJ is injective, then S²(LJ) = 0 and S(LJ) is injective."))),
                DescribeRole.Theorem)),
        []));
}
