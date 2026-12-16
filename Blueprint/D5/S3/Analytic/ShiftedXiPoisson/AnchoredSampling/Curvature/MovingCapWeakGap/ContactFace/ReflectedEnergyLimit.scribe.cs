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
                          "Fix a radial root and write d = w − W(t) for the positive contact gap. "
                        + "The actual capped Hessian attains its infimum Q. "
                        + "Its attainers share their scaled depth. Let m be the unique "
                        + "fixed-reference minimizer on the common closed face interval, "
                        + "and write Eₘ for its normalized excess.")),
                    Paragraph(Text(
                          "At inward coordinate v ≥ 0 and signed angular coordinate td b, "
                        + "sample r = m + td u and z = (r, r + t²d v). Subtract Q + t²Eₘ from "
                        + "each actual reflected Hessian value and divide by t⁴d². The limits "
                        + "are (H + D)u² − 2av + G₀b² − 4kab at arcsin(t²db) and "
                        + "(H + D)u² − 2av + G₀b² + 4kab at π − arcsin(t²db), with a = HD/(H + D). "
                        + "Convergence holds uniformly on each bounded box for every attaining reference.")),
                    Paragraph(Text(
                          "Stationarity at m gives the quadratic tangential term. "
                        + "The full sample derivative vanishes at the actual interior reference depth. "
                        + "Its variation toward the face minimum gives the limiting inward slope "
                        + "after division by d. The rotated mixed coefficient at the same sample "
                        + "supplies the signed angular term."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Contact + "ContactFace/UpperFaceMinimum")),
            DocumentEdge.Dependency.Create(GidRef.Create(Contact + "ContactFace/AngularThreshold")),
            DocumentEdge.Dependency.Create(GidRef.Create(Contact + "ContactDeficit")),
            DocumentEdge.Dependency.Create(GidRef.Create(Contact + "ContactBranchVariableGeometry")),
            DocumentEdge.Dependency.Create(GidRef.Create(Contact + "ContactBranchDisagreementVolume")),
            DocumentEdge.Dependency.Create(GidRef.Create(Contact + "ContactOptimizerInvariantLaw"))
        ]));
}
