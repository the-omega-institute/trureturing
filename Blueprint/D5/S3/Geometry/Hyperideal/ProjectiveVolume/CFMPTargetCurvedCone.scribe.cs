using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;
internal sealed class CFMPTargetCurvedConeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CFMPTargetCurvedCone", H("Exact nonlinear normal cone membership"), Blocks(
            Describe.Lean(DescribeId.Create("cone-poly-gap"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPTargetCurvedCone.conePoly_gap"),
                H("Exact monotonic polynomial gap"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The explicit compatibility polynomial satisfies the displayed linear lower bound on its difference over a nonnegative ordered coefficient interval."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cone-membership-iff"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPTargetCurvedCone.cone_membership_iff"),
                H("Exact quadratic cone membership"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For nonnegative total and admissible marginals, the finite quadratic coefficient compatibility system is feasible exactly when the endpoint signs have the stated order."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("four-extreme-rays-excluded"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPTargetCurvedCone.four_extreme_rays_excluded"),
                H("All four naive extreme rays excluded"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The four extreme directions of the naive square generator cone fail the actual quadratic compatibility condition."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("strict-interior-witness"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPTargetCurvedCone.strict_interior_witness"),
                H("Exact strict endpoint witness"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The stated rational marginal triple satisfies the compatibility equation and both strict endpoint signs. The actual nonpolyhedral geometric tangent cone attachment is a separate written argument."))), DescribeRole.Theorem))));
}
