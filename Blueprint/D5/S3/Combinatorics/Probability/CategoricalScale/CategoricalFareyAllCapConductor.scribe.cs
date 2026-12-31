using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability.CategoricalScale;
internal sealed class CategoricalFareyAllCapConductorDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CategoricalFareyAllCapConductor", H("All determinant caps: universal positive-box Farey scale sufficiency"), Blocks(
            Paragraph(Text("Every positive FareyPairScale works for the actual surjective intrinsic integer matrix positive box with positive determinant cap, in arbitrary rank and nullity. The theorem integrates the all-cap one-dimensional Farey interval result, improved nonprimitive vertex geometry, exact small arithmetic bounds, the determinant-six exceptional actual polygon, and the finite and analytic large-cap conductors. Actual dependent marginal tables follow from the original matrix image. This module asserts the sufficiency direction; the exact-cap necessity carrier and equivalence to adjacent Farey interval tests are separate results.")),
            Describe.Lean(DescribeId.Create("farey-small-terminal-ray-grid"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareyAllCapConductor.farey_small_terminal_ray_grid"),
                H("Small determinant actual ray completion"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use the improved retained vertex envelope, exact small arithmetic certificates and the strengthened gcd-one, even-reflection and normalized height mechanisms on the actual integral lifted rays. All gcd branches provide a grid point."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("farey-all-dimension-stripe"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareyAllCapConductor.farey_all_dimension_stripe"),
                H("All determinant caps and all stripe dimensions"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Dimension zero and one, primitive relative facets, smallest two-dimensional heights, the determinant-six exceptional geometric slice, the finite checked determinant ranges and the analytic large determinant theorem exhaust all cases. The integral point is lifted back to the original closed stripe."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("farey-positive-box-grid"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareyAllCapConductor.farey_positive_box_grid"),
                H("Actual positive capped kernel chart"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The prior strict-box perturbation supplies a closed stripe lying inside the actual capped box, and the unified Farey theorem supplies an integral grid in that stripe."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("farey-own-lattice-sum-coordinates"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareyAllCapConductor.farey_own_lattice_sum_coordinates"),
                H("Original surjective matrix in split coordinates"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual integer split matrix and complementary minor bound transfer the original positive preimage to the strict kernel box; the returned integral grid preserves the exact original matrix image."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("farey-own-lattice-box"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareyAllCapConductor.farey_own_lattice_box"),
                H("Original integral box on arbitrary finite columns"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Transport the finite original column type to split coordinates, use the all-cap own-lattice result, and transfer the actual integral bounded table back."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-farey-categorical-box"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareyAllCapConductor.actual_farey_categorical_box"),
                H("Literal dependent categorical marginals"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If equality of intrinsic matrix images implies equality of the original dependent marginal maps, every positive FareyPairScale gives a capped integral table with every marginal exactly scaled from the signed target."))), DescribeRole.Theorem)
        )));
}
