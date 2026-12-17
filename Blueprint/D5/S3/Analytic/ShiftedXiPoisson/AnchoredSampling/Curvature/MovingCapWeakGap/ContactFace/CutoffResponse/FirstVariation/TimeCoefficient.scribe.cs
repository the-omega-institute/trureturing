using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation;

internal sealed class TimeCoefficientDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TimeCoefficient";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Closed coefficients of the signed cutoff volume",
        H("Closed coefficients of the signed cutoff volume"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("actual-time-cutoff-coefficient"),
                DeclarationHandle.Create(Module + ".actual_time_cutoff_coefficient"),
                H("Evaluation of the time coefficient"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For every auxiliary disk radius above √a, the derivative of the uncut mass along the face-level slope is C₀(4k−3E₁₂/(H+D)+2W′(0)u²/k), where u=D/(H+D)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("moving-cap-fixed-reference-closed-coefficients"),
                DeclarationHandle.Create(Module + ".moving_cap_fixed_reference_closed_coefficients"),
                H("Uniform first variation with both coefficients evaluated"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix a root of the radial numerator. Use the actual signed disagreement volume at cutoff Q+t²E(m)+t⁴d²ℓ, where m minimizes the reference energy E on the interval [k−R,k+R]. Divide by td³ with d=w−W(t)>0. The linear terms have coefficients C₀(4k−3E₁₂/(H+D)+2su²/k) and −2C₀u²/k with W′(0)=Wₛ′(0)=s=(k²α+γ/k³)/(2D)−k². For each bounded cutoff interval the o(t+|w−k|) remainder is uniform over all attaining references and all positive ratios d/t."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TimeEnergy")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TimeMass")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TransverseCoefficient"))
        ]));
}
