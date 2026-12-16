using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace;

internal sealed class FaceMinimumChartVolumeDocument : IScribeDocumentDefinition
{
    private const string Root =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Full-chart disagreement at the face-minimum cutoff",
        H("Cutoff-dependent profile of the full signed chart"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("face-minimum-chart-volume-rate"),
                DeclarationHandle.Create(Root + "ContactFace/FaceMinimumChartVolume.face_minimum_chart_volume_rate"),
                H("The full chart follows the scaled contact profile above contact"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                          "Fix a root ρ of anchorRadialNumerator. Use the leading gap and anchor "
                        + "scale at (ρ,1) to define k = (3 leadingGap/(2 anchorScaleCoefficient))^(1/5), "
                        + "H = 5 anchorScaleCoefficient, D = radialCoefficient(ρ,ρ,1), "
                        + "and G = jointSeparation(ρ,(0,k,k)). The score is the line Hessian for "
                        + "weights (1,0,t⁵) and cap ρ/(1−tw). Let Q be its infimum over capped "
                        + "depths and unit directions.")),
                    Paragraph(Text(
                          "There are R,T > 0 and a contact curve W with W(0)=k and C² regularity "
                        + "at zero. For 0<t<T and |w−k|<T the infimum is attained. All attainers share "
                        + "their restored depth pair, whose upper depth equals 1 exactly when "
                        + "w≤W(t). Choose C,K≥0 and 0<δ≤T. In the window 0<t<δ, |w−k|<δ and "
                        + "W(t)<w, let y be any capped unit-direction attainer, x its scaled "
                        + "depth pair, d = w−W(t), and e = t+|w−k|. The energy "
                        + "E(r) = normalizedReferenceExcess(ρ,w,(t,x,(r,r))) has its unique "
                        + "minimum m on [k−R,k+R] in the interior. Choose ℓ after fixing m.")),
                    Paragraph(Text(
                          "For a signed sample ((r,q),β), restore the depths to "
                        + "(1−t(q+r),1−t(q−r)). Both gates require ordered positive depths at most "
                        + "1 and |tβ|<1. Rotate the same attaining reference direction by "
                        + "arcsin(tβ) or π−arcsin(tβ) and test the score strictly below "
                        + "Q+t²E(m)+t⁴d²ℓ. Let V be Lebesgue volume of the symmetric difference "
                        + "of these gates in the full signed coordinates.")),
                    Paragraph(Text(
                          "Set b = E(m)/d²+t²ℓ and a = HD/(H+D). For 0 < b ≤ H, the model for "
                        + "V/(td³) is 32k b^(3/2)/(3G√H) − 16k max(0,b−a)^(3/2)/(3G√(H+D)). "
                        + "Its absolute error is at most C b^(3/2)(e+d√b). The same constants and "
                        + "window serve all attaining references and all cutoffs in this range. "
                        + "Whenever |ℓ|t² ≤ e, b belongs to that range and V/(td³) differs from "
                        + "32k a^(3/2)/(3G√H) by at most Ke, with K independent of ℓ.")),
                    Paragraph(Text(
                          "With s = d√b the strict thresholds coincide. The optimizer boundary "
                        + "identifies the two contact curves. Apply the centered finite-scale "
                        + "comparison at offset 1/√b and multiply by b^(3/2). The exact ellipse "
                        + "deficit supplies the cap term below profile saturation and the plateau "
                        + "supplies the rest. The face estimate bounds |b−a| by a multiple of e "
                        + "under |ℓ|t² ≤ e, and s is bounded by a multiple of e.")),
                    Paragraph(Text(
                          "The bound b≤H is equivalent to offset 1/√b≥1/√H. In the ellipse "
                        + "Hu²+Dv²<1, the omitted cap u−v>1/√b then forces v<0. Below that "
                        + "offset the cap can include v>0, where the absolute weight contributes "
                        + "an extra term. For H=D=1 and b=4, the ellipse point (u,v)=(3/4,1/8) "
                        + "lies in the omitted cap with v>0.")),
                    Paragraph(Text(
                          "The proof controls the first remainder in magnitude. Its coefficient "
                        + "and dependence on the path and cutoff require a higher-order comparison."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Root + "ContactFace/UpperFaceMinimum")),
            DocumentEdge.Dependency.Create(GidRef.Create(Root + "ContactBranchActiveRate")),
            DocumentEdge.Dependency.Create(GidRef.Create(Root + "ContactProfileEllipseDeficit"))
        ]));
}
