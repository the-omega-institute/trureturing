using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability;
internal sealed class ForestPairReductionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "ForestPairReduction", H("Forest pair mass identifies categorical three-channel fibres"), Blocks(
            Describe.Lean(DescribeId.Create("forest-endpoint-kernel-zero"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/ForestPairReduction.forest_endpoint_kernel_zero"),
                H("Forest endpoint incidence has zero integer kernel"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("A nonempty support of nonzero pair weights must have an endpoint leaf, contradicting a zero marginal there."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("forest-three-marginal-iff"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/ForestPairReduction.forest_three_marginal_iff"),
                H("Exact three-to-two categorical marginal equivalence"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("The first two marginals determine distinct-pair totals; the third is unchanged under grouping cells by edge pair."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("forest-actual-two-channel-iff"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/ForestPairReduction.forest_actual_two_channel_iff"),
                H("Actual reduced controlled-meet observations"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("Reuses the actual protected positive-horizon row and column observation equivalences for zero-extended tables. The original three-channel completion, induced-cycle Markov degree, Hall and dimension results are proved in the companion theory, not asserted here as native."))), DescribeRole.Theorem))));
}
