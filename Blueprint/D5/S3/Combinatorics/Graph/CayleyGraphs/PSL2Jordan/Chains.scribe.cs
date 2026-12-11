using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan;

internal sealed class ChainsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Chains.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Universal zero Jordan chains", H("Universal zero Jordan chains"),
        Blocks(
            Describe.Lean(DescribeId.Create("psl2-jordan-projective-chain-family"),
                DeclarationHandle.Create(Prefix + "projective_chain_family"), H("Chains for the forward projective action"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For q congruent to 3 modulo 4, there is a linear map J from the mean-zero functions to projective-pair functions such that the forward operator squared kills J and the forward operator composed with J is injective."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-chain-parameter-finrank"),
                DeclarationHandle.Create(Prefix + "chain_parameter_finrank"), H("Number of independent bottoms"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The affine chart has q+1 points and the mean-zero functions form a space of dimension q."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-b-q-chain-family"),
                DeclarationHandle.Create(Prefix + "B_q_chain_family"), H("Chains for the literal column operator"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Transport the q-dimensional family along coordinate swap to obtain independent length-two zero chains for B_q."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-b-q-rank-gap"),
                DeclarationHandle.Create(Prefix + "B_q_rank_gap"), H("Rank bound for B_q"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For q congruent to 3 modulo 4, rank(B_q) minus rank(B_q squared) is at least q."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-cayley-chain-family"),
                DeclarationHandle.Create(Prefix + "cayley_chain_family"), H("Chains for Section 2 adjacency"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every projective base pair the orbit pullback gives q independent length-two zero Jordan chains for the exact Cayley matrix."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-cayley-rank-gap"),
                DeclarationHandle.Create(Prefix + "cayley_rank_gap"), H("Rank bound for the Cayley matrix"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For q congruent to 3 modulo 4, rank(A) minus rank(A squared) is at least q."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-cayley-nondiagonalizable"),
                DeclarationHandle.Create(Prefix + "cayley_nondiagonalizable"), H("Detection at zero"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The nonzero image of a chain top belongs to the zero eigenspace and to the image of A. The eigenspaces cannot span the complex vertex-function space, since in that case its image would lie in the direct sum of the nonzero eigenspaces."))),
                DescribeRole.Theorem)),
        []));
}
