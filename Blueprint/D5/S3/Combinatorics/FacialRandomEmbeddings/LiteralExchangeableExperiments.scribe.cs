using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;
internal sealed class LiteralExchangeableExperimentsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Universal exchangeable signed-word decision experiments",
        H("Universal exchangeable signed-word decision experiments"), Blocks(
            Describe.Lean(DescribeId.Create("symmetric-event-fibre-transport"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralExchangeableExperiments.restriction_mask_card_invariant"),
                H("Every permutation-invariant restriction has equal same-count mask cardinalities"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The literal two-cap owned-mark transport supplies a bijection on the original pinned signed words. Any symmetric property of the whole word may be retained across this transport."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("universal-common-count-kernel"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralExchangeableExperiments.literal_universal_symmetric_kernel"),
                H("One count-to-mask kernel recovers all symmetric conditional laws"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The same Markov kernel works simultaneously for every nonempty permutation-invariant restriction, independently of the hidden property and its probability."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("uniform-count-class-kernel"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralExchangeableExperiments.literal_kernel_uniform"),
                H("The common inverse is uniform on compatible observed masks"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Same-count physical fibre masses coincide exactly. The inverse samples uniformly from the masks with the observed count; it assigns zero mass to incompatible masks."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("universal-finite-decision-sufficiency"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralExchangeableExperiments.literal_count_sufficient_all_decisions"),
                H("Count suffices for every finite decision problem on the exchangeable family"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every normalized nonnegative full-mask decision kernel has a count-only implementation preserving every rational payoff under every allowed hidden event. This includes arbitrary finite hypothesis families, not only the collision-free minimax example."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("deterministic-reverse-decision-simulation"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralExchangeableExperiments.literal_mask_simulates_count_decisions"),
                H("The reverse decision simulation is deterministic cardinality"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The reverse map works on every subset of the original carrier. Together the two simulations give exact finite Blackwell equivalence of the mask and count observations on every permutation-invariant family."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("binomial-common-inverse"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralExchangeableExperiments.literal_kernel_binomial"),
                H("The universal physical inverse has an exact binomial law"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The original signed-word excess coefficient and inventory powers cancel from the ratio of mask and count masses. The common inverse is exactly the reciprocal binomial coefficient for selecting the observed extra caps among the free sites."))), DescribeRole.Theorem))));
}
