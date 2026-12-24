using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;
internal sealed class LiteralCollisionCountGainDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Strict decision gain from the physical cap count",
        H("Strict decision gain from the physical cap count"), Blocks(
            Describe.Lean(DescribeId.Create("literal-weighted-acceptance"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCollisionCountGain.acceptance_weighted"),
                H("The two directional distances separate support leakage from Pearson divergence"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For event probability alpha and observed count marginals p and q, the physical-weighted distance is 1 minus alpha minus the physical mass on empty event fibres. The collision-free weighted distance is 1 minus alpha minus alpha times the Pearson chi-square divergence of q relative to p. The equalities use actual uniform conditional rows and their zero-weight fallback."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("literal-physical-tail"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCollisionCountGain.physical_tail_nonempty"),
                H("Every admissible shortfall of at least two has a physical cap count beyond the collision-free ceiling"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use one mark-three site, the remaining mark-two sites, and the original cap flags. The protected two-cap gluing identity gives the exact shortfall while one fewer noncap site creates support leakage."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("literal-strict-gain"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCollisionCountGain.literal_minimax_strict_gain"),
                H("Literal cap-count observation strictly improves blind minimax reconstruction"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The exact physical tail and the support/chi-square formulas construct a normalized legal common decoder with maximal error strictly below half the total variation of the original full uniform word laws. No asymptotic approximation or independent sampler assertion is required."))), DescribeRole.Theorem))));
}
