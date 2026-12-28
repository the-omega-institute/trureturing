using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;
internal sealed class CFMPLiteralCurvedTargetDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CFMPLiteralCurvedTarget", H("Literal rank-three curved target normal attachment"), Blocks(
            Describe.Lean(DescribeId.Create("curved-delta-table"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPLiteralCurvedTarget.curved_delta_table"),
                H("Exact second-root determinant table"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each of the eighteen literal cells under the second quotient-owner assignment has the exact original determinant defect in the displayed table."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("curved-all-nonnegative"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPLiteralCurvedTarget.curved_all_nonnegative"),
                H("All actual defects nonnegative"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The second root has no strictly negative original Gram defect in any actual cell."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("curved-ordinary-coverage"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPLiteralCurvedTarget.curved_ordinary_coverage"),
                H("All-owner ordinary coverage"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every one of the ten actual owner labels occurs at a positive original Gram-defect cell."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-normal-transport"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPLiteralCurvedTarget.actual_normal_transport"),
                H("Actual quotient-owner normal transport"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The literal original normal row on the actual quotient agrees exactly with the finite index row through the verified owner equivalence."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("boundary-normal-exact"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPLiteralCurvedTarget.boundary_normal_exact"),
                H("Exact literal compressed boundary normal"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each boundary cell has precisely 144 times the displayed four-positive/two-negative owner coefficient row."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("boundary-row-counts"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPLiteralCurvedTarget.boundary_row_counts"),
                H("Exact four boundary classes"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The four literal owner-pair classes occur with exact multiplicities two, three, two, two."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("normal-relation"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPLiteralCurvedTarget.normal_relation"),
                H("Parallelogram dependence"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The four finite compressed normal rows satisfy the exact parallelogram relation."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("normal-basis-independent"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPLiteralCurvedTarget.normal_basis_independent"),
                H("Independent three normal generators"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The base normal and two varying-owner differences have independent coefficients."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("curved-common-tangent"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPLiteralCurvedTarget.curved_common_tangent"),
                H("Exact common tangent relations"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The common kernel of the four finite normal forms is exactly the two owner equalities and the remaining displayed row equation. The analytic tangent-cone formula and curved boundary attachment are separate written arguments."))), DescribeRole.Theorem))));
}
