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
            DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactBranchUniformProfile")),
         DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactBranchSmallExcess"))]));
}
