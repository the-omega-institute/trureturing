using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability;

internal sealed class AnchoredFacetMarginalDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "AnchoredFacetMarginal", H("Arbitrary face menu anchored decomposition"), Blocks(
            Describe.Lean(
                DescribeId.Create("coefficients-reconstruct"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/AnchoredFacetMarginal.coefficients_reconstruct"),
                H("Coefficients invert reconstruction"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The integer tensor contrast transform and coefficient extraction invert each other for any additive commutative group."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("reconstruct-coefficients"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/AnchoredFacetMarginal.reconstruct_coefficients"),
                H("Reconstruction inverts coefficients"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every finite dependent-product table equals its explicit anchored contrast expansion."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exists-unique-reconstruct"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/AnchoredFacetMarginal.existsUnique_reconstruct"),
                H("Unique contrast expansion"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every signed group-valued table has unique integral contrast coordinates."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("coefficient-eq-support-marginal"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/AnchoredFacetMarginal.coefficient_eq_support_marginal"),
                H("Coefficient is its literal support marginal"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every full assignment coefficient is the marginal at the coordinates where it differs from its anchor."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("coefficients-face-marginal"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/AnchoredFacetMarginal.coefficients_faceMarginal"),
                H("Face projection keeps exactly supported coefficients"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A coefficient survives exactly when its support lies inside the retained face."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("face-marginal-reconstruct"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/AnchoredFacetMarginal.faceMarginal_reconstruct"),
                H("Marginal of the reconstructed table"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The reconstructed marginal results by setting invisible coordinates to zero."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("same-menu-iff-visible-coefficients"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/AnchoredFacetMarginal.same_menu_iff_visible_coefficients"),
                H("Exact visibility for arbitrary menus"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two tables have the same selected face marginals exactly when every visible contrast agrees."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exists-unique-invisible-coordinates"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/AnchoredFacetMarginal.existsUnique_invisible_coordinates"),
                H("Unique free invisible kernel"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Arbitrary invisible additive-group coordinates uniquely parametrize zero-menu marginals."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("face-marginal-compose"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/AnchoredFacetMarginal.faceMarginal_compose"),
                H("Face intersection composition"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Successive anchored marginal operations equal the intersection marginal."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exists-joint-iff-menu-consistent"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/AnchoredFacetMarginal.exists_joint_iff_menu_consistent"),
                H("Exact signed consistency lift"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A family of anchored face tables extends to a signed group-valued joint precisely when each lies on its face and pairwise intersection marginals agree."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("actual-face-observation-eq-iff-marginal"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/AnchoredFacetMarginal.actual_face_observation_eq_iff_marginal"),
                H("Actual face observations identify marginals"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At every positive sampling horizon, nonnegative hidden tables have equal separate singleton face experiments iff their literal face marginals coincide."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("actual-menu-observations-eq-iff-visible"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/AnchoredFacetMarginal.actual_menu_observations_eq_iff_visible"),
                H("Exact actual menu observation visibility"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("All separate positive-horizon face observations agree precisely on visible anchored contrast coordinates."))), DescribeRole.Theorem))));
}
