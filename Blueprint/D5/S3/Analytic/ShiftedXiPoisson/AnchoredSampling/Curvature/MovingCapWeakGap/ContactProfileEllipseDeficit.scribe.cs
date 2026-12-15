using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap;

internal sealed class ContactProfileEllipseDeficitDocument : IScribeDocumentDefinition
{
    private const string Moving =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The weighted cap before saturation",
        H("Exact deficit and its rate at saturation"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("contact-profile-ellipse-deficit"),
                DeclarationHandle.Create(Moving + "ContactProfileEllipseDeficit.contact_profile_ellipse_deficit"),
                H("Exact deficit of the contact profile"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                          "For H,D,G₀>0 and real k, let a=HD/(H+D) and C=√(1/H+1/D). "
                        + "For 1/√H≤L≤C, the weighted contact profile satisfies "
                        + "Φ(C)−Φ(L)=[16k/(3G₀√(H+D))](1−aL²)^(3/2).")),
                    Paragraph(Text(
                          "At p=u−v>L, the ellipse condition forces v<0. The area-preserving "
                        + "coordinates p=u−v and x=v+Hp/(H+D) give energy ap²+(H+D)x² "
                        + "and weight Hp/(H+D)−x. The odd term integrates to zero on each symmetric "
                        + "x-section. Integrating the remaining section widths up to p=C gives the formula."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("contact-profile-ellipse-deficit-limit"),
                DeclarationHandle.Create(Moving + "ContactProfileEllipseDeficit.contact_profile_ellipse_deficit_limit"),
                H("The approach to the plateau from below"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                          "Under the same assumptions, (Φ(C)−Φ(C−e))/e^(3/2) tends to "
                        + "[16k/(3G₀√(H+D))](2/C)^(3/2) as e tends to zero from above.")),
                    Paragraph(Text(
                          "The exact formula applies eventually. Its base factors as "
                        + "1−a(C−e)²=e·a(2C−e), with aC²=1. Divide by the positive power of e "
                        + "and take the continuous limit of the remaining factor."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactBranchUniformProfile")),
         DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactBranchSmallExcess"))]));
}
