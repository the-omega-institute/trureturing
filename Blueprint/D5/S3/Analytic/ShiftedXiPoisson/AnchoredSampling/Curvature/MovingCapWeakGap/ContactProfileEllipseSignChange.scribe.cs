using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap;

internal sealed class ContactProfileEllipseSignChangeDocument : IScribeDocumentDefinition
{
    private const string Moving =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The ellipse weight sign change",
        H("Cubic correction at the weight sign change"),
        Blocks(Describe.Lean(
            DescribeId.Create("contact-profile-sign-change-cubic-limit"),
            DeclarationHandle.Create(Moving + "ContactProfileEllipseSignChange.contact_profile_sign_change_cubic_limit"),
            H("The first correction to the signed cap"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                      "For H,D,G₀>0 and real k, set b=1/√H, C=√(1/H+1/D) and a=HD/(H+D). "
                    + "Write B(L)=[16k/(3G₀√(H+D))](1−aL²)^(3/2). "
                    + "As δ tends to zero from above, [Φ(C)−Φ(b−δ)−B(b−δ)]/δ³ tends to 8Dk/(3G₀).")),
                Paragraph(Text(
                      "The signed weight −v gives B. On the omitted region with v>0, "
                    + "the absolute weight adds 2v. At height v between zero and δ, the width "
                    + "is the positive part of b√(1−Dv²)−(b−δ+v). Its weighted integral lies "
                    + "between (δ−bDδ²)³/6 and δ³/6 for sufficiently small positive δ. "
                    + "The two bounds divided by δ³ have limit 1/6."))),
            DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactProfileEllipseDeficit")),
         DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactBranchUniformProfile")),
         DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactBranchSmallExcess"))]));
}
