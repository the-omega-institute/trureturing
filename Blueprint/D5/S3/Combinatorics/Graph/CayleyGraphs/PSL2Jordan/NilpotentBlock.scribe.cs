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
                Blocks(Paragraph(Text("The pairings in equality and signed order have entries nq, nqχ(2), −nqχ(2), and −nq, where n = q+1."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-projective-sourcerow-two-copy-block"),
                DeclarationHandle.Create(Prefix + "projective_sourceRow_two_copy_block"), H("Action on the two copies"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For q congruent to 3 modulo 4 the block has rows (d,dχ(2)) and (−dχ(2),−d), with d = |C|/(q−1). The cardinality is that of the actual connection set, including in characteristic three."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-projective-sourcerow-jordan-tops"),
                DeclarationHandle.Create(Prefix + "projective_sourceRow_jordan_tops"), H("The explicit zero-chain construction"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use the first contracted copy as the family of tops. The two-copy block annihilates their images after one more application, and its first coordinate is injective on the tops."))),
                DescribeRole.Theorem)),
        []));
}
