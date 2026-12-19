using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;

internal sealed class PhysicalSupportClearanceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact radial support clearance and longitudinal interpolation.",
        H("Exact radial support clearance and longitudinal interpolation"),
        Blocks(
            Describe.Lean(DescribeId.Create("rest-sphere-clearance"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/PhysicalSupportClearance.rest_sphere_clearance"),
                H("Sharp clearance over the full rest-frame tangent sphere"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Let h>0, r≥0 and let the spatial normal N in R³ satisfy Σ N_i²=1+h². Every unit tangent direction w has signed support h cosh(r)+(Σ w_i N_i)sinh(r)>0 exactly when sinh(r)<h. The lower value is attained by w=−N/sqrt(1+h²)."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("interpolated-margin"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/PhysicalSupportClearance.interpolated_margin"),
                H("Positive endpoint supports control every interpolated position"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For m≥0, h₀,h₁≥m, u,v≥0 and u+v>0, the sinh-weighted interpolation (sinh(v)h₀+sinh(u)h₁)/sinh(u+v) is at least m/cosh((u+v)/2). With equal endpoint values m and a positive half-length a, equality holds at u=v=a. This estimates the actual support whenever the prescribed rest-frame and axial coordinates have been constructed."))), DescribeRole.Theorem))));
}
