using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.Experiment;

internal sealed class CalibratedClockContrastDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two calibrated readouts give an exact scalar contrast interval.",
        H("A two-readout contrast for a common clock offset"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("calibrated-clock-contrast-interval"),
                DeclarationHandle.Create("D5/S3/ConceptDynamics/Experiment/CalibratedClockContrast.contrast_interval_iff"),
                H("Exact attainable interval of a clock-calibrated contrast"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Weight the first readout by the nominal second clock tangent and subtract the second readout times the nominal first tangent. This cancels the shared nominal timing term. The remaining interval is centered on the same contrast of the two signal readings.")),
                    Paragraph(Text("The interval radius adds two allowances. Timing calibration contributes the shared phase cap times the absolute-weighted calibration bounds. Additive readout errors contribute their absolute-weighted bounds. Aligned calibration errors and scaled phase and residual values attain every scalar value in the interval.")),
                    Paragraph(Text("The continuum replay compares two calibrated tides in the conserved shear model. It bounds both the signed contrast and the two-dimensional reading map over specified phase ranges.")),
                    Paragraph(Text("Independent replay https://github.com/the-omega-institute/trureturing-experiments/pull/1820"))),
                DescribeRole.Theorem)), []));
}
