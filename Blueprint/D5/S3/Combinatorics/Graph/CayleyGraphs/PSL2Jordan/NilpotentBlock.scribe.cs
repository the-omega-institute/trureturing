using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan;

internal sealed class NilpotentBlockDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/NilpotentBlock.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The nilpotent block", H("The nilpotent block"),
        Blocks(
            Describe.Lean(DescribeId.Create("psl2-jordan-projective-translation-pairings"),
                DeclarationHandle.Create(Prefix + "projective_translation_pairings"), H("The four normalized coefficients"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a finite field F of odd characteristic with χ(−1) = −1, write q = |F| and n = q+1. Over a coefficient field K of characteristic zero, suppose a group element h acts by translation by 1 on the affine points and fixes infinity. For the shift (h,h⁻¹), the four pairings in equality and signed order are nq, nqχ(2), −nqχ(2), and −nq."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-projective-sourcerow-two-copy-block"),
                DeclarationHandle.Create(Prefix + "projective_sourceRow_two_copy_block"), H("Action on the two copies"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Let F be a finite field of cardinality q with q ≡ 3 mod 4, and K a coefficient field of characteristic zero. A group G acts on the affine chart with infinity, and h acts by a ↦ a+1 on the affine chart and fixes infinity. The finset C consists of exactly the three-family connections of h. Assume the signed kernel is diagonally G-invariant and the action is transitive on diagonal triples, on ordered unequal pairs, and within each sign class of distinct triples. On the contractions of pairs of mean-zero functions the source-row action is given by the block with rows (d,dχ(2)) and (−dχ(2),−d), with d = |C|/(q−1). The cardinality counts the actual union, including in characteristic three."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-projective-sourcerow-jordan-tops"),
                DeclarationHandle.Create(Prefix + "projective_sourceRow_jordan_tops"), H("The explicit zero-chain construction"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Let F be a finite field of cardinality q with q ≡ 3 mod 4, and K a coefficient field of characteristic zero. A group G acts on the affine chart with infinity, and h acts by a ↦ a+1 on the affine chart and fixes infinity. The finset C consists of exactly the three-family connections of h. Assume the signed kernel is diagonally G-invariant and the action is transitive on diagonal triples, on ordered unequal pairs, and within each sign class of distinct triples. There is a linear map J from mean-zero functions on the projective line to functions on projective pairs for which the source-row sum B satisfies B²J = 0 and BJ is injective."))),
                DescribeRole.Theorem)),
        []));
}
