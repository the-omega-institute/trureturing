using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.Experiment;

internal sealed class RetardedSpatialTimingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An attained linear timing endpoint and an integrated quadratic error for a spatial phase field.",
        H("Spatial timing shifts of a filtered retarded tide"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("retarded-spatial-timing-envelope"),
                DeclarationHandle.Create("D5/S3/ConceptDynamics/Experiment/RetardedSpatialTiming.spatial_shift_envelope"),
                H("Sharp linear envelope under spatial timing shifts"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Each source point contributes one local filtered readout, with all signed taps using the same phase shift at that point. The greatest first-order score change is the phase radius times the integral of the absolute local slope. A measurable representative of the slope yields a sign field that attains this endpoint.")),
                    Paragraph(Text("The nonlinear discrepancy from the first-order response is bounded by half the squared radius times the integral of the local curvature envelope. The hypotheses include integrability of the shifted readouts for the allowed measurable fields.")),
                    Paragraph(Text("The continuum replay bounds the integral of the local signed slope at finite radius and verifies an explicit slab field for the nonlinear lower bound. The spatial shifts represent retarded sampling or path errors.")),
                    Paragraph(Text("Independent replay https://github.com/the-omega-institute/trureturing-experiments/pull/1787"))),
                DescribeRole.Theorem)), []));
}
