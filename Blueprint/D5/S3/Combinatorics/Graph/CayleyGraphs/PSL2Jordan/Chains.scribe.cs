using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan;

internal sealed class ChainsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Chains.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/CayleyGrowth/razafimahatratra2026nondiagonalizable");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Universal zero Jordan chains", H("Universal zero Jordan chains"),
        Blocks(
            Describe.Lean(DescribeId.Create("psl2-jordan-projective-chain-family"),
                DeclarationHandle.Create(Prefix + "projective_chain_family"), H("Chains for the forward projective action"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Let F be a finite field of cardinality q with q ≡ 3 mod 4. Over ℂ, there is a linear map J from the mean-zero functions on the projective line to functions on projective pairs. The forward operator composed twice with J is zero, and composed once with J it is injective."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-chain-parameter-finrank"),
                DeclarationHandle.Create(Prefix + "chain_parameter_finrank"), H("Number of independent bottoms"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a finite field F of cardinality q, the projective line consists of the q affine points and infinity. Its space of complex mean-zero functions has dimension q."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-b-q-chain-family"),
                DeclarationHandle.Create(Prefix + "B_q_chain_family"), H("Chains for the literal column operator"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Let F be a finite field of cardinality q with q ≡ 3 mod 4. Over ℂ, there is a linear map J from the mean-zero functions on the projective line to functions on projective pairs such that B_q composed twice with J is zero and B_q composed once with J is injective."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-b-q-rank-gap"),
                DeclarationHandle.Create(Prefix + "B_q_rank_gap"), H("Rank bound for B_q"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Let F be a finite field of cardinality q with q ≡ 3 mod 4. Over ℂ, rank(B_q) minus rank(B_q²) is at least q for the literal column permutation sum B_q. This is the rank bound in Question 4.2. Whether the bound is always attained remains open."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-cayley-chain-family"),
                DeclarationHandle.Create(Prefix + "cayley_chain_family"), H("Chains for Section 2 adjacency"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Let F be a finite field of cardinality q with q ≡ 3 mod 4. Over ℂ, for each projective base pair there is a linear map J from the mean-zero functions on the projective line to functions on the Cayley vertices. The exact Section 2 adjacency A composed twice with J is zero, and composed once with J it is injective."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-cayley-rank-gap"),
                DeclarationHandle.Create(Prefix + "cayley_rank_gap"), H("Rank bound for the Cayley matrix"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Let F be a finite field of cardinality q with q ≡ 3 mod 4. Over ℂ, rank(A) minus rank(A²) is at least q for the exact Section 2 Cayley adjacency A. The inequality can be strict. For q = 3, exact rational elimination gives ranks 36 and 9, which are preserved over ℂ."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-cayley-nondiagonalizable"),
                DeclarationHandle.Create(Prefix + "cayley_nondiagonalizable"), H("Detection at zero"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Let F be a finite field of cardinality q with q ≡ 3 mod 4. Over ℂ, the eigenspaces of the exact Section 2 Cayley adjacency A fail to span the vertex-function space. This proves Conjecture 4.1. A nonzero chain bottom lies in the image and in the zero eigenspace, giving the detection requested in Question 4.2."))),
                DescribeRole.Theorem)),
        []));
}
