using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace;

internal sealed class LocalDisagreementDocument : IScribeDocumentDefinition
{
    private const string Contact =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Reflected disagreement near the upper cap face",
        H("Positive local volume between the two thresholds"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("moving-cap-positive-disagreement-near-face-minimum"),
                DeclarationHandle.Create(
                    Contact + "ContactFace/LocalDisagreement.moving_cap_positive_disagreement_near_face_minimum"),
                H("Local positive measure above contact"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                          "Fix a radial root ρ and its contact center k. A sufficiently small "
                        + "uniform window in t and w has a common scaled depth x for all capped "
                        + "Hessian attainers. Above the actual contact curve, the fixed-reference "
                        + "excess E and the direction-optimized excess F attain their minima on "
                        + "a common closed face interval I centered at k. Let r_F be the unique "
                        + "interior minimizer of F.")),
                    Paragraph(Text(
                          "For every attaining reference and every s>0 with min_I F<s²<min_I E, "
                        + "take the two reflected strict gates at Hessian cutoff Q+t²s². Their "
                        + "symmetric difference has positive Lebesgue volume in the signed chart "
                        + "within every positive-radius depth neighborhood of (r_F,r_F). "
                        + "Here Q is the attained capped Hessian infimum.")),
                    Paragraph(Text(
                          "An antipodal representative of the minimizing sample axis at r_F lies inside |tb|<1. "
                        + "The positive rotated diagonal separation puts the average of the "
                        + "reflected values above the cutoff. One value is below it. Both strict "
                        + "inequalities persist through a perturbation to feasible interior depths, "
                        + "where an open patch gives the claimed positive volume."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Contact + "ContactFace/AngularThreshold")),
            DocumentEdge.Dependency.Create(GidRef.Create(Contact + "ContactFace/UpperFaceMinimum")),
            DocumentEdge.Dependency.Create(GidRef.Create(Contact + "ContactBranchDisagreementVolume")),
            DocumentEdge.Dependency.Create(GidRef.Create(Contact + "ContactOptimizerInvariantLaw")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/GlobalDirectionGain"))
        ]));
}

