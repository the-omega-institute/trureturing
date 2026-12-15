using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap;

internal sealed class ContactProfileActiveQuinticDocument : IScribeDocumentDefinition
{
    private const string Moving =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Fifth-order correction at the tilted endpoint",
        H("The fifth-order term of the tilted contact profile"),
        Blocks(Describe.Lean(
            DescribeId.Create("contact-profile-active-quintic"),
            DeclarationHandle.Create(Moving + "ContactProfileActiveQuintic.contact_profile_active_quintic"),
            H("The next term after the cubic correction"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                      "For H,D>0 and real k,G₀, with Lean division by zero giving zero, let Φ be the weighted contact profile and "
                    + "c₃=k(H+D)(H−D)/(3G₀H²D²). As ℓ tends to positive infinity, "
                    + "ℓ⁵[Φ(−ℓ)−2k/(G₀Hℓ)−c₃/ℓ³] tends to "
                    + "k(H+D)²(3D²−6HD−H²)/(24G₀H³D⁴). "
                    + "On H=D the coefficient is −2k/(3G₀H³).")),
                Paragraph(Text(
                      "Positive H and D make the quadratic form coercive and give a bounded "
                    + "elliptic section with a positive support root.")),
                Paragraph(Text(
                      "The support equation gives the polynomial term. The coordinate z=ℓ³(Q−q) "
                    + "rescales the clipping loss onto a fixed compact interval. Its limiting "
                    + "integral contributes at fifth order. Transferring this coefficient along a scale path "
                    + "requires an o(ℓ⁻⁵) difference between the normalized volume and the profile."))),
            DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactProfileActiveCubic")),
         DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactBranchUniformProfile"))]));
}
