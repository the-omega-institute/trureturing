using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature;

internal sealed class AllPathSampleLocalizationDocument : IScribeDocumentDefinition
{
    private const string Curvature =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Locate near-minimizing Hessian samples along arbitrary moving caps",
        H("Relative sample depths at the radial threshold"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("all-path-near-minimizers-localize"),
                DeclarationHandle.Create(Curvature + "AllPathSampleLocalization.all_path_near_minimizers_localize"),
                H("Sample localization at the current offset"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let ρ be the anchor radial root, let t tend to zero from above, "
                        + "and let the cap c(t) tend to ρ. Use anchor weight one and gap weights "
                        + "t⁵s(t) and t⁵(1−s(t)), with s eventually in [0,1]. Write W=(1−ρ/c)/t. "
                        + "For the threshold coefficients A, b and D, let z(w)>0 minimize the "
                        + "centered profile Ay²+b/y³+D((y−w)₊²−(−w)₊²), and let P(w) be its minimum.")),
                    Paragraph(Text(
                        "For an eventually feasible directional sample with depths 0<u<v≤1 and "
                        + "Euclidean unit direction, write H for its normalized Hessian and Q "
                        + "for the capped infimum. If (H−Q)/(t²P(W)) tends to zero, then "
                        + "(v−u)/(2tz(W)) tends to one and "
                        + "(1−(u+v)/2−t max(W,z(W)))/(tz(W)) tends to zero.")),
                    Paragraph(Text(
                        "A subsequence of offsets converges in the extended real line. Extend "
                        + "the cap and sample away from its times by using a matching offset path "
                        + "and feasible approximate minimizers. Finite offsets use continuity "
                        + "of the scalar optimizer, and the positive end uses its constant "
                        + "branch. At the negative end the stationary equation gives the limit "
                        + "(−w)^(1/4)z(w) → (3b/(2D))^(1/4). This converts the subcritical "
                        + "sample scale into the current optimizer scale.")),
                    Paragraph(Text(
                        "The relative limits hold for oscillating offsets. Explicit uniform "
                        + "rates for the Hessian sample errors remain open."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "FiniteOffsetLocalization")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "ProfileHalfGap")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "SaturatedSampleLocalization")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "SubcriticalSampleLocalization")),
        ]));
}
