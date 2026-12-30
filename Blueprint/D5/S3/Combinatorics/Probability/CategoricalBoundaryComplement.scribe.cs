using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability;
internal sealed class CategoricalBoundaryComplementDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CategoricalBoundaryComplement", H("Original closed intrinsic integer box conductor with exact signed period"), Blocks(
            Paragraph(Text("The sharp joint determinant-period upper theorem of the manuscript Sharp boundary scale conductor for intrinsic integer boxes, including literal categorical cactus carriers (DAG_BOUNDARY_SCALE_SHARP.md, blob b890791a5d4d00434bfd409146262ebb3edcf174, commit 23771bd61a1501a07417b6b58fd2fbfa4206306d) is now proved on the original closed intrinsic integer box. Start with any surjective integral matrix, a positive full-row determinant cap, integral coordinate caps, and a nonempty real target fibre. The exact native minimal-face reduction supplies the literal free columns and their strict real residual witness. This module constructs actual integral coordinates on their free image lattice, selects a full minor attaining its intrinsic determinant, and extends the corresponding literal original columns to a nonsingular full original panel by rational basis extension. The exact complementary determinant product yields the required period-determinant budget. Applying the native relative-face conductor and transporting back proves the precise signed residual period, exclusion of every nonmultiple and bounded integral feasibility at every allowed normalized scale at or above the floor-divided determinant-only threshold. No exposing covector or saturated lattice coordinate chart is assumed. Zero caps and rank-zero free faces are included by the prior literal reduction and empty determinant conventions.")),
            Describe.Lean(DescribeId.Create("rational-surj-of-integer-surj"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalBoundaryComplement.rational_surj_of_integer_surj"),
                H("Signed integral surjectivity extends to rational column span"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Take the actual signed preimages of every standard basis vector and extend rational coefficients."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rational-inj-of-integer-inj"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalBoundaryComplement.rational_inj_of_integer_inj"),
                H("Integral column independence extends to the rational fraction field"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The integer column matrix is injective, its columns remain integrally independent under coordinate casting, and fraction-field localization gives rational independence."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("original-column-completion"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalBoundaryComplement.original_column_completion"),
                H("Independent selected literal columns extend to an original full panel"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The full rational column span contains the selected independent family; extend within the set of literal original columns, reindex the basis with the selected columns first, and choose the complementary original indices. The resulting integral square panel has nonzero determinant."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("integer-surj-has-full-minor"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalBoundaryComplement.integer_surj_has_full_minor"),
                H("Actual nonzero full minor exists for every surjective matrix"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Apply original-column basis completion to the empty selected family and transport the determinant to the original finite rows."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("image-lattice-factorization"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalBoundaryComplement.image_lattice_factorization"),
                H("Construct genuine free-image integral coordinates"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Choose an integral basis of the actual image submodule. The original matrix is exactly the product of its injective integral image embedding and surjective integer coordinate matrix. Rank-nullity supplies the exact column cardinality."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("integer-surj-full-minor-max"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalBoundaryComplement.integer_surj_full_minor_max"),
                H("Choose the actual attained positive full-minor maximum"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The finite maximum over literal column selections is positive because a nonzero full minor exists, and a selected full minor attains it."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("original-closed-box-period-conductor"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalBoundaryComplement.original_closed_box_period_conductor"),
                H("Unconditional original closed-box determinant-period theorem"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Construct the minimal coordinate face, its original literal free-column matrix, a genuine free-image lattice basis, actual attained intrinsic maximal minor and independent complementary original columns. The full original determinant budget bounds the complementary panel product. The exact signed residual period and normalized relative-face positive conductor then transport through the exact closed-box reduction. No complementary panel, normalized matrix, exposed face, strict global witness, rank or period is supplied as an assumption."))), DescribeRole.Theorem)
        )));
}
