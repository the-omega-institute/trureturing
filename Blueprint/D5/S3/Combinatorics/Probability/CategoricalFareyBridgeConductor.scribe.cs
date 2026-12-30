using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability;
internal sealed class CategoricalFareyBridgeConductorDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CategoricalFareyBridgeConductor", H("Universal positive-box Farey scale sufficiency for caps at least 36"), Blocks(
            Paragraph(Text("The finite checked consecutive-denomination certificates and terminal height arithmetic are now attached to actual real stripe geometry, the primitive-facet descent, and the original integral matrix with strictly positive real preimage. Together with the analytic large determinant theorem this proves every positive FareyPairScale works for every determinant cap at least 36, in arbitrary dimension. The smaller cap spectrum and the necessity direction are separate results and are not claimed by this module.")),
            Describe.Lean(DescribeId.Create("farey-pair-scale-finite-lower"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalFareyBridgeConductor.farey_pair_scale_finite_lower"),
                H("Actual Farey pair tests imply finite group bound"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Consecutive positive denominations are coprime, so each actual FareyPairScale supplies all hypotheses of the checked finite lower certificate."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("farey-finite-terminal-ray-grid"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalFareyBridgeConductor.farey_finite_terminal_ray_grid"),
                H("Finite terminal simplex stripe grid"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use the actual normalized ray heights and the finite arithmetic bounds. Coprime heights, gcd-one coins without a coprime pair, even residue reflection and higher gcd branches all produce a stripe grid in the original lifted rays."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("farey-finite-terminal-stripe"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalFareyBridgeConductor.farey_finite_terminal_stripe"),
                H("Actual active-vertex terminal grid"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Intrinsic rows give compact stripe geometry and a full affine simplex. Active full minors give bounded denominators, and the augmented determinant gives the nonsingular lifted ray panel."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("farey-all-dimension-stripe-from-36"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalFareyBridgeConductor.farey_all_dimension_stripe_from_36"),
                H("Unified finite and analytic determinant ranges"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For caps 36 through 200 induct on the dimension, descending a genuine primitive facet or applying the terminal power bound and finite ray theorem. For caps at least 201 use the earlier analytic all-dimensional stripe theorem."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("farey-positive-box-grid-from-36"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalFareyBridgeConductor.farey_positive_box_grid_from_36"),
                H("Positive capped kernel grid"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The existing strict-box perturbation produces a stripe contained in the actual capped box. The unified stripe theorem constructs an integral grid at the demanded scale."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("farey-own-lattice-sum-coordinates-from-36"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalFareyBridgeConductor.farey_own_lattice_sum_coordinates_from_36"),
                H("Surjective integer matrix in split coordinates"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use the actual kernel splitting, row generation and complementary-minor transport to preserve the original signed target and caps. Kernel annihilation yields the exact scaled target."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("farey-own-lattice-box-from-36"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalFareyBridgeConductor.farey_own_lattice_box_from_36"),
                H("Original positive box for any finite column type"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Transport the actual finite column type to intrinsic image and kernel coordinates, solve the positive capped box there, and return the integral table in the original coordinates."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-farey-categorical-box-from-36"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalFareyBridgeConductor.actual_farey_categorical_box_from_36"),
                H("Actual dependent categorical marginals"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("When equality in intrinsic matrix coordinates implies equality of each literal dependent marginal, the returned capped integral table scales every actual marginal of the signed target exactly."))), DescribeRole.Theorem)
        )));
}
