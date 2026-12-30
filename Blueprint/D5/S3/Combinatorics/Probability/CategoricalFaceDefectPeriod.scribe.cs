using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability;
internal sealed class CategoricalFaceDefectPeriodDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CategoricalFaceDefectPeriod", H("Actual minimal-face defect and signed period"), Blocks(
            Paragraph(Text("The actual free-column lattice of a nonempty closed integer box can be compressed integrally to its image basis. Retaining each actual forced column preserves surjectivity of the original intrinsic row map. Rank-nullity then controls how many coordinates must be forced; a nontrivial signed period requires excess forced coordinates beyond the codimension of the free image.")),
            Describe.Lean(DescribeId.Create("defect-matrix-surjective"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalFaceDefectPeriod.defectMatrix_surjective"),
                H("Surjectivity after free-image compression"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An actual free-column image factorization allows replacement of the free columns by its image basis while retaining every literal forced column. The combined row map is still onto the original integral target lattice."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-face-defect"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalFaceDefectPeriod.actual_face_defect"),
                H("Actual free image and forced coordinate rank bound"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The free image rank plus the forced-coordinate count is at least the original row rank. If equality holds, any nonzero signed representable scale for the actual face residual yields a signed representation at scale one."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-face-no-excess-all-signed"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalFaceDefectPeriod.actual_face_no_excess_all_signed"),
                H("No period obstruction at zero excess"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a nonempty closed real box fibre, equality of the free image rank plus forced-coordinate count with the row rank ensures signed representability at every integer scale. This is a signed free-lattice result, not bounded integer feasibility at every positive scale."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-nontrivial-period-forced-excess"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalFaceDefectPeriod.actual_nontrivial_period_forced_excess"),
                H("Nontrivial period requires excess forced coordinates"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If the exact signed scale subgroup has positive generator greater than one, the forced-coordinate count exceeds the codimension of the free image by at least one. The actual rank-one exact-cap compatibility refinement is separate written mathematics."))), DescribeRole.Theorem)
        )));
}
