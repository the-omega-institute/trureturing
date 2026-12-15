using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap;

internal sealed class ContactBranchSmallExcessDocument : IScribeDocumentDefinition
{
    private const string Moving = "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Small-excess asymptotics of the disagreement coefficient",
        H("A weighted half-ellipse at contact"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("moving-cap-branch-disagreement-small-excess"),
                DeclarationHandle.Create(Moving +
                    "ContactBranchSmallExcess.moving_cap_branch_disagreement_small_excess"),
                H("The small-excess coefficient"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                          "Fix a root ρ of anchorRadialNumerator. Write A=anchorScaleCoefficient(ρ,1), "
                        + "B=leadingGap(ρ,1), D=radialCoefficient(ρ,ρ,1), k=(3B/(2A))^(1/5) and "
                        + "G=jointSeparation(ρ,(0,k,k)). Let F(r,q)=A(r²−k²)+D(q−k)²+B/r³−B/k³ and "
                        + "C(r,q)=−rρ(q−k)(−76+106ρ−72ρ²)/(2(1−ρ)²).")),
                    Paragraph(Text(
                          "Let K(ε) be the depth integral of 4|C(r,q)|/G over 0<r≤q with F(r,q)<ε. "
                        + "As ε tends to zero through positive values, K(ε)/ε^(3/2) tends to "
                        + "16k/(3G√(5A)). K is the coefficient obtained after taking the volume limit "
                        + "at fixed excess in the signed chart.")),
                    Paragraph(Text(
                          "The stationary balance 2Ak⁵=3B factors the radial excess as A(r−k)² times "
                        + "1+(6kr²+4k²r+2k³)/(3r³). This factor is at least one on r>0 and tends to five "
                        + "as r approaches k. The radial-root equation gives |C(r,q)|=2Dr|q−k| on r>0.")),
                    Paragraph(Text(
                          "Set r=k+√ε u and q=k+√ε v. The area factor is ε and the weight contributes "
                        + "another √ε. The limiting region is u≤v and 5Au²+Dv²<1. A fixed rectangle "
                        + "contains the scaled support, and the ellipse boundary has zero area. "
                        + "Central inversion splits the even weight |v| equally across u=v. Its integral "
                        + "on the half-ellipse is 2/(3D√(5A)), giving the stated limit."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactBranchDisagreementCoefficient")),
         DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactCurve"))]));
}

