using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap;

internal sealed class ContactSublevelVolumeDocument : IScribeDocumentDefinition
{
    private const string Moving =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Volume of near-minimizing Hessian samples at moving-cap contact",
        H("A relative volume estimate"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("moving-cap-sublevel-volume"),
                DeclarationHandle.Create(Moving + "ContactSublevelVolume.moving_cap_sublevel_volume"),
                H("The volume across cap contact"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                          "Fix a root ρ of the anchor radial numerator. Let A, D and G₀ denote the "
                        + "positive anchor, radial and directional coefficients of the contact model. "
                        + "Use cap ρ/(1−tW) and weights (1,0,t⁵) at positive scale t near contact. "
                        + "Use ordinary Lebesgue measure on the original ordered depths and arc length "
                        + "of total mass 2π for unit directions.")),
                    Paragraph(Text(
                          "Let Q be the attained Hessian infimum. At an attaining sample write "
                        + "(r⋆,q⋆) for the scaled depths, s=q⋆−r⋆ for the slack and μ for the "
                        + "q component of the reduced profile gradient. Here μ≥0, s≥0 and μs=0. "
                        + "Set a=5AD/(5A+D), w=√(ε/a), λ=μw/ε and σ=s/w. "
                        + "The reference volume is 4t³εwπ/√((5A+D)G₀) times the integral of "
                        + "the positive part of 1−v²−λv over v>−σ.")),
                    Paragraph(Text(
                          "For every relative tolerance η>0 there is β>0. For all (t,W) sufficiently "
                        + "close to contact with t>0, the volume of the actual samples with "
                        + "H<Q+εt² lies between (1−η)₊ and (1+η) times the reference volume for "
                        + "every 0<ε<β.")),
                    Paragraph(Text(
                          "In scaled depths, center the normal displacement at the optimum and "
                        + "complete the square in the tangential displacement. This change of "
                        + "variables preserves area. Integrate the elliptical transverse slices "
                        + "and use v=(q−r−s)/w. The depth reconstruction has absolute determinant "
                        + "2t². The two allowed arcs yield the angular density "
                        + "2t/√(1−t²b²) for the normalized determinant b.")),
                    Paragraph(Text(
                          "The joint depth and direction estimate sandwiches actual samples between "
                        + "model sublevels at slightly different thresholds. Contraction toward the "
                        + "attained sample preserves the feasible half-space and multiplies model "
                        + "volume by the cube of the contraction factor. This comparison controls "
                        + "the relative error uniformly, including when the scaled multiplier grows."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactCurve")),
            DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactProfile")),
            DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactJointDirection"))
        ]));
}
