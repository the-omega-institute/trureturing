using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability;
internal sealed class CategoricalBoundaryPeriodConductorDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CategoricalBoundaryPeriodConductor", H("Exact signed scale period and normalized relative-face conductor"), Blocks(
            Paragraph(Text("This is the native relative-face arithmetic core of the manuscript Sharp boundary scale conductor for intrinsic integer boxes, including literal categorical cactus carriers (DAG_BOUNDARY_SCALE_SHARP.md), commit 23771bd61a1501a07417b6b58fd2fbfa4206306d, blob b890791a5d4d00434bfd409146262ebb3edcf174. A genuinely nonsingular integral complementary panel for the free image basis provides an actual signed positive determinant scale by adjugate, with all complementary coordinates vanishing in the real inverse chart. A least positive signed scale is proved to characterize all signed scales by Euclidean division. The exact determinant product identity and integral determinant budget bound the period times the intrinsic face minor. The universal positive own-lattice conductor then gives all allowed normalized scales at or above the sharp floor-divided determinant threshold. The integral complementary panel, its budget, the surjective intrinsic free matrix and the strict free witness are explicit hypotheses; construction of these objects from an arbitrary original closed box is separate.")),
            Describe.Lean(DescribeId.Create("signedscale-exact-period"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalBoundaryPeriodConductor.signedScale_exact_period"),
                H("Exact signed-lattice period"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The least positive signed scale exists whenever a positive signed scale is supplied; Euclidean remainders give precisely all integer multiples."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("completion-signed-scale"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalBoundaryPeriodConductor.completion_signed_scale"),
                H("Actual adjugate signed scale from complementary panel"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The full nonsingular integer panel yields a signed witness at its absolute determinant. The complementary coordinate entries are zero by injectivity in the real chart, leaving an actual integral free-lattice witness."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("boundary-completion-determinant-product"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalBoundaryPeriodConductor.boundary_completion_determinant_product"),
                H("Exact completed determinant product"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Multiplying the genuine complementary panel by a block diagonal matrix of the selected intrinsic face minor and the identity gives the full determinant product."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("boundary-normalized-conductor-bound"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalBoundaryPeriodConductor.boundary_normalized_conductor_bound"),
                H("Joint period and determinant normalized conductor bound"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The product bound implies the intrinsic determinant is at most the floored quotient, and the positive conductor is monotone."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("relative-face-normalized-conductor"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalBoundaryPeriodConductor.relative_face_normalized_conductor"),
                H("Actual normalized strict free-face box completion"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The original positive box theorem applies to the genuine surjective face coordinates at the period-scaled integral target and caps, then transports the result through the actual free basis."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("boundary-relative-face-period-conductor"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalBoundaryPeriodConductor.boundary_relative_face_period_conductor"),
                H("Exact relative-face signed period and guaranteed bounded tail"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The complementary certificate gives a positive signed scale, hence a genuine period whose product with the intrinsic face determinant is bounded. For every normalized scale at or above the floor-divided determinant threshold the literal factored free matrix has an integer capped completion."))), DescribeRole.Theorem)
        )));
}
