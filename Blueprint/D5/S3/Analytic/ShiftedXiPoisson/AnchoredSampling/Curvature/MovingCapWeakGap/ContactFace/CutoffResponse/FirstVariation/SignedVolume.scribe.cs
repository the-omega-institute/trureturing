using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation;

internal sealed class SignedVolumeDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/SignedVolume";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Uniform first variation at a single signed cutoff",
        H("Uniform first variation at a single signed cutoff"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("moving-cap-fixed-reference-first-variation"),
                DeclarationHandle.Create(Module + ".moving_cap_fixed_reference_first_variation"),
                H("Uniform first variation at a single signed cutoff"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix a radial root. Above the contact curve set d=w−W(t), and use one attaining reference and its face minimum m in the threshold Q+t²E(m)+t⁴d²ℓ.")),
                    Paragraph(Text("The volume divided by td³ equals 32k(√a)³/(3G₀√H) plus a linear function of (t,w−k) and a remainder of order o(t+|w−k|). For each bounded interval of ℓ the same remainder estimate holds for all attaining references and every positive ratio d/t.")),
                    Paragraph(Text("The smooth stationary branch and gap quotient determine the differential Bf of the normalized affine-face energy at the minimizing coordinate D/(H+D). The time and weight coefficients are DM((0,k),a)[v,Bf v] for v=(1,0) and v=(0,1), where M is the uncut polar mass. Clipping and angular substitution contribute only higher-order errors."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/ReferenceChart")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/ChartMass")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/ClippingRadius")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/SmoothData")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FixedReference"))
        ]));
}
