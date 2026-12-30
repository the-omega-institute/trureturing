using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability;
internal sealed class CategoricalBoundarySharpConductorDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CategoricalBoundarySharpConductor", H("Sharp closed-box determinant and period at every parameter pair"), Blocks(
            Paragraph(Text("This formalizes the exact five-column sharpness construction of the manuscript Sharp boundary scale conductor for intrinsic integer boxes, including literal categorical cactus carriers (DAG_BOUNDARY_SCALE_SHARP.md), at blob b890791a5d4d00434bfd409146262ebb3edcf174, commit 23771bd61a1501a07417b6b58fd2fbfa4206306d. For every positive prescribed determinant and every positive period at most that determinant, the literal rank-two matrix is surjective in its own coordinates and has exactly the requested maximum absolute full minor. The scaled closed-box target lies on the first-two-column exposed face and has a strict real relative-face witness. All feasible positive scales are multiples of the prescribed period; in the normalized quotient they are precisely the consecutive-coin semigroup, with all positive scales above the sharp universal conductor and the last gap attained whenever the normalized determinant is at least three. This is the native original intrinsic five-column matrix result. The source manuscript has a separate actual connected categorical cactus lift; no new native ternary-cactus construction is claimed here.")),
            Describe.Lean(DescribeId.Create("boundary-coeff-bounds"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalBoundarySharpConductor.boundary_coeff_bounds"),
                H("Normalized coefficients and full determinant budget"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The smaller consecutive coefficient is at least one, is at most the larger coefficient, and both scaled coefficients are bounded by the original determinant parameter."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("boundary-matrix-surjective"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalBoundarySharpConductor.boundary_matrix_surjective"),
                H("Original five-column matrix surjective"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two literal height-one columns with first coordinates zero and one furnish a signed integral witness for every target."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("boundary-matrix-full-minor-cap"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalBoundarySharpConductor.boundary_matrix_full_minor_cap"),
                H("All literal two-row full minors bounded"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exact determinant evaluation of all column pairs, including repetition, proves the full original bound."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("boundary-matrix-full-minor-attained"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalBoundarySharpConductor.boundary_matrix_full_minor_attained"),
                H("Original full determinant maximum reached"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The height-one columns with first coordinates zero and the determinant parameter attain the specified maximum, including nondividing periods."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("boundary-positive-relative-witness"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalBoundarySharpConductor.boundary_positive_relative_witness"),
                H("Strict real witness on the free boundary coordinates"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The first two coordinates equal the reciprocal of the sum of their positive scaled coefficients; the last three height-one coordinates are zero."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("boundary-scaled-box-iff"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalBoundarySharpConductor.boundary_scaled_box_iff"),
                H("Exact original boundary box reduction"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The height equation forces the last three nonnegative coordinates to zero. The original bounded matrix problem is exactly the bounded consecutive-coin equation."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("boundary-scale-period-coin-iff"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalBoundarySharpConductor.boundary_scale_period_coin_iff"),
                H("Closed-box feasibility iff normalized coin representation"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The exact period multiple and normalized nonnegative coin equation are necessary and sufficient; the upper caps are automatic because each normalized coefficient is at least one."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("boundary-period-necessary"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalBoundarySharpConductor.boundary_period_necessary"),
                H("Permanent exclusion of every nonmultiple"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every actual scaled integral box solution has scale divisible by the prescribed positive period."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("boundary-sharp-tail"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalBoundarySharpConductor.boundary_sharp_tail"),
                H("Every allowed scale beyond the exact normalized conductor"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For normalized determinant one or two the unit coin supplies every positive quotient. For larger determinant the existing sharp consecutive-coin matrix theorem supplies every quotient at or beyond the universal conductor, with no assumption that the period divides the determinant."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("boundary-sharp-last-gap"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalBoundarySharpConductor.boundary_sharp_last_gap"),
                H("Last allowed-scale gap attained"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("When the normalized determinant is at least three, the exact previous positive quotient is excluded by the existing consecutive-coin last-gap theorem."))), DescribeRole.Theorem)
        )));
}
