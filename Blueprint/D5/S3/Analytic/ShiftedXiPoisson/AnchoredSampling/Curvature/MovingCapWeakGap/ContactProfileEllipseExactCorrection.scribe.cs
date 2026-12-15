using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap;

internal sealed class ContactProfileEllipseExactCorrectionDocument : IScribeDocumentDefinition
{
    private const string Moving =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The positive-height correction to the ellipse deficit",
        H("Exact correction for a nonnegative cut"),
        Blocks(Describe.Lean(
            DescribeId.Create("contact-profile-exact-positive-correction"),
            DeclarationHandle.Create(Moving + "ContactProfileEllipseExactCorrection.contact_profile_exact_positive_correction"),
            H("The weighted correction below the sign threshold"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                      "For H,D,G₀>0, real k and 0≤L≤b=1/√H, set a=HD/(H+D), C=√(1/H+1/D), "
                    + "and V=[√(H+D−HDL²)−HL]/(H+D). "
                    + "Write B(L)=[16k/(3G₀√(H+D))](1−aL²)^(3/2). "
                    + "Then Φ(C)−Φ(L)−B(L) equals (16Dk/G₀)"
                    + "{b[1−(1−DV²)^(3/2)]/(3D)−LV²/2−V³/3}.")),
                Paragraph(Text(
                      "The energy H(L+v)²+Dv² is strictly increasing for v≥0 and reaches one at V. "
                    + "For 0<v<V, the omitted horizontal section has width b√(1−Dv²)−L−v. "
                    + "Integrating this width against v gives the correction, including the empty "
                    + "positive-height region at L=b."))),
            DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactProfileEllipseSignChange")),
         DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactProfileEllipseDeficit")),
         DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactBranchUniformProfile")),
         DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactBranchSmallExcess"))]));
}
