using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation;

internal sealed class TransverseCoefficientDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TransverseCoefficient";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Closed transverse coefficient of the signed cutoff",
        H("Closed transverse coefficient of the signed cutoff"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("actual-transverse-cutoff-coefficient"),
                DeclarationHandle.Create(Module + ".actual_transverse_cutoff_coefficient"),
                H("Evaluation of the transverse coefficient"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The derivative of the uncut mass composed with the face level has transverse coefficient −2C₀(D/(H+D))²/k, where C₀=32k(√a)³/(3G₀√H) and a=HD/(H+D). The coefficient is independent of the auxiliary disk radius above √a."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("moving-cap-fixed-reference-transverse-coefficient"),
                DeclarationHandle.Create(Module + ".moving_cap_fixed_reference_transverse_coefficient"),
                H("Uniform expansion with the closed transverse coefficient"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("At a radial root, divide the actual signed branch disagreement volume by td³, with d=w−W(t)>0. Its transverse linear term is −2C₀(D/(H+D))²(w−k)/k. The time coefficient is the differential of the uncut mass along the time direction with the corresponding face-level derivative.")),
                    Paragraph(Text("For each bounded cutoff interval, the o(t+|w−k|) remainder is uniform over all attaining references and all positive ratios d/t."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TransverseMass")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TransverseData")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/SignedVolume"))
        ]));
}
