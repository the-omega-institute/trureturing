using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap;

internal sealed class ContactProfileActiveCubicDocument : IScribeDocumentDefinition
{
    private const string Moving =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cubic correction at the tilted endpoint",
        H("The tilted contact-profile endpoint"),
        Blocks(Describe.Lean(
            DescribeId.Create("contact-profile-active-cubic"),
            DeclarationHandle.Create(Moving + "ContactProfileActiveCubic.contact_profile_active_cubic"),
            H("The next term as the negative offset diverges"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                      "For H,D,G₀>0 and real k, let Φ be the weighted contact profile. "
                    + "As ℓ tends to positive infinity, ℓ³[Φ(−ℓ)−2k/(G₀Hℓ)] tends to "
                    + "k(H+D)(H−D)/(3G₀H²D²). The coefficient vanishes when H=D.")),
                Paragraph(Text(
                      "The shear q=v−u and completion of the square give intervals with radius r "
                    + "and a translated weight |x+mq|, where m=H/(H+D). "
                    + "The section integral is r²+(mq)²−max(0,mq−r)². "
                    + "The quadratic identity for the positive support endpoint evaluates the polynomial contribution. "
                    + "The clipping term has height of order ℓ⁻² and width of order ℓ⁻³. "
                    + "A correction to the original disagreement volume requires a separate approximation rate."))),
            DescribeRole.Theorem),
        Describe.Lean(
            DescribeId.Create("contact-profile-active-quintic"),
            DeclarationHandle.Create(Moving + "ContactProfileActiveCubic.contact_profile_active_quintic"),
            H("The fifth-order term as the negative offset diverges"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                      "Subtract the leading term and the cubic term from Φ(−ℓ), then multiply by ℓ⁵. "
                    + "The result tends to k(H+D)²(3D²−6HD−H²)/(24G₀H³D⁴). "
                    + "On H=D this becomes −2k/(3G₀H³).")),
                Paragraph(Text(
                      "Write z=ℓ³(Q−q) on the clipping region. The scaled integrand converges on a "
                    + "fixed compact interval and is bounded by a constant. Its integral contributes "
                    + "at fifth order. The support equation gives the other fifth-order contribution. "
                    + "A coefficient for the original normalized volume requires an error of order o(ℓ⁻⁵)."))),
            DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactBranchUniformProfile")),
         DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactBranchSmallExcess"))]));
}
