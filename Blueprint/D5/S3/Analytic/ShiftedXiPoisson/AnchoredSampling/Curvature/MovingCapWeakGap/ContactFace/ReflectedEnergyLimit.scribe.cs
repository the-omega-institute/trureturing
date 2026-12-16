using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace;

internal sealed class ReflectedEnergyLimitDocument : IScribeDocumentDefinition
{
    private const string Contact =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Uniform reflected energy limits at the upper cap face",
        H("Centered limits at the threshold scale"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("actual-reflected-face-limit"),
                DeclarationHandle.Create(
                    Contact + "ContactFace/ReflectedEnergyLimit.actual_reflected_face_limit"),
                H("Both reflected energies on a bounded rescaled box"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                          "Fix a radial root. There are a local contact curve with W(0) = k that is C² at zero, "
                        + "a closed face interval about k, and a positive parameter radius. For positive t and "
                        + "offsets w in this radius about (0,k), the capped line Hessian with weights (1,0,t⁵) "
                        + "attains its infimum Q on the feasible unit directions. Its attainers share their depth. "
                        + "The upper restored depth is 1 exactly when w ≤ W(t). For d = w − W(t) > 0 and any "
                        + "attaining reference, let m be the unique interior minimum of the fixed-reference "
                        + "energy on the face interval and write Eₘ for its normalized excess.")),
                    Paragraph(Text(
                          "At inward coordinate v ≥ 0 and signed angular coordinate td b, "
                        + "sample r = m + td u and z = (r, r + t²d v). Subtract Q + t²Eₘ from "
                        + "each actual reflected Hessian value and divide by t⁴d². The limits "
                        + "are (H + D)u² − 2av + G₀b² − 4kab at arcsin(t²db) and "
                        + "(H + D)u² − 2av + G₀b² + 4kab at π − arcsin(t²db), with a = HD/(H + D). "
                        + "For every fixed B > 0 with |u|, |b| ≤ B and 0 ≤ v ≤ B, the restored sample depths "
                        + "are feasible and |t²db| < 1 in a sufficiently small window. As (t,w) tends to (0,k) "
                        + "through t > 0 and d > 0, convergence is uniform on that box over all attaining references. "
                        + "Here H is five times the anchor scale coefficient, D is the radial coefficient, "
                        + "and G₀ is the limiting diagonal separation at (0,k,k).")),
                    Paragraph(Text(
                          "Stationarity at m gives the quadratic tangential term. "
                        + "The full sample derivative vanishes at the actual interior reference depth. "
                        + "Its variation toward the face minimum gives the limiting inward slope "
                        + "after division by d. The rotated mixed coefficient at the same sample "
                        + "supplies the signed angular term. The local estimate also supplies the feasible "
                        + "chart for each attaining reference."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Contact + "ContactFace/UpperFaceMinimum")),
            DocumentEdge.Dependency.Create(GidRef.Create(Contact + "ContactFace/AngularThreshold")),
            DocumentEdge.Dependency.Create(GidRef.Create(Contact + "ContactDeficit")),
            DocumentEdge.Dependency.Create(GidRef.Create(Contact + "ContactBranchDisagreementVolume")),
            DocumentEdge.Dependency.Create(GidRef.Create(Contact + "ContactOptimizerInvariantLaw"))
        ]));
}
