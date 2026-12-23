using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse;

internal sealed class ChartRatesDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/ChartRates";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Energy and coefficients of the fixed-reference chart",
        H("Energy and coefficients of the fixed-reference chart"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("stationary-depth-chart-rates"),
                DeclarationHandle.Create(Module + ".stationary_depth_chart_rates"),
                H("Uniform expansion on a bounded depth chart"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("At a stationary reference, the normalized excess in the depth displacement d q is close to Hq₁²+Dq₂². The normalized mixed coefficient is close to 2Dkq₂, and the separation is close to G. The errors are linear in the common parameter controlling the approach to contact."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("actual-radial-cutoff-energy-rate"),
                DeclarationHandle.Create(Module + ".actual_radial_cutoff_energy_rate"),
                H("The shifted radial energy has the same limiting slope"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("On bounded radial rays the derivative of the normalized reference energy approaches 2r(Hv₁²+Dv₂²). The angular shift changes the derivative by a uniformly bounded multiple of t². The weight remains bounded and converges to the absolute mixed coefficient divided by the limiting separation with the angular factor of four."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cutoff-integrands-continuous-on-chart"),
                DeclarationHandle.Create(Module + ".cutoff_integrands_continuous_on_chart"),
                H("Local continuity of the actual cutoff integrands"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Near contact the separation stays positive. The shifted depth energy and the angular slice weight are continuous on the corresponding depth chart."))),
                DescribeRole.Theorem))));
}
