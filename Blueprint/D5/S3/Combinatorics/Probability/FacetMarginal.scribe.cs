using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability;
internal sealed class FacetMarginalDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Signed face marginals and complete tripartite fibres",
        H("Actual separate flat face observations and signed integral recovery"), Blocks(
            Describe.Lean(DescribeId.Create("actual-tripartite-observations-eq-iff-contrast"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/FacetMarginal.actual_tripartite_observations_eq_iff_contrast"),
                H("Actual three-channel equivalence is unique signed contrast coordinates"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Encode each pair label as a singleton; meeting different labels yields the empty set. The protected controlled-meet theorem identifies the actual full positive-horizon observation with the pushforward. On a complete tripartite grid, literal pair-label fibre sums are the three coordinate marginals. Equality of all three separate observations for two nonnegative hidden weights is equivalent to their signed difference being the contrast extension of one unique off-anchor array. This consumes the exact kernel parametrization, not merely dimensional rank or abstract channel equality."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exists-joint-iff-pairwise-consistent"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/FacetMarginal.exists_joint_iff_pairwise_consistent"),
                H("Complete-grid pair marginals admit a signed joint exactly when their overlaps agree"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Fix one anchor in each finite alphabet. Three prescribed pair arrays have a joint over any additive commutative group precisely when the three common one-coordinate marginals agree. An explicit seven-term anchored inclusion-exclusion lift supplies the joint using only addition and subtraction; in particular the integer image has no divisibility obstruction. This is a signed consistency theorem; it does not assert a nonnegative coupling or marginal-polytope feasibility."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exists-unique-zero-pair-marginals"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/FacetMarginal.existsUnique_zero_pair_marginals"),
                H("The complete-grid zero-marginal kernel has free off-anchor coordinates"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every off-anchor box array over any additive commutative group extends uniquely to a complete tripartite array with all three pair marginals zero. The extension fills each anchor coordinate by the negative sum of its other coordinates, in each axis. This gives integral coordinates for the full signed kernel independent of divisions or real rank. The full arbitrary-coordinate-face menu theorem, sparse support threshold and topological torsion are separate written results, not claimed by this declaration."))),
                DescribeRole.Theorem))));
}
