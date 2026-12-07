using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.Experiment;

internal sealed class RetardedTidalTimingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The filtered retarded tide under common and spatially varying timing errors.",
        H("Timing error of a filtered retarded tide"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("retarded-tidal-timing-error"),
                DeclarationHandle.Create("D5/S3/ConceptDynamics/Experiment/RetardedTidalTiming.timing_error"),
                H("Retarded readout under source timing errors"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Sample a Bochner-integrable retarded spatial response using finitely many signed taps. If the timing offset is common to every source point, the entire filtered readout translates by that offset.")),
                    Paragraph(Text("For a spatial offset, use a derivative envelope on each local segment between the original and shifted retarded times. The absolute readout change is bounded by the integral of path weight times derivative envelope times absolute offset, multiplied by the absolute gain and the sum of absolute tap weights.")),
                    Paragraph(Text("In the linearized cross-tide model the integrand uses two time derivatives of the cross stress, so a timing envelope controls its third time derivative. A common translation preserves source conservation. Reinterpreting spatially shifted samples as a new stress tensor introduces spatial derivatives of the offset in the divergence.")),
                    Paragraph(Text("The finite-distance replay evaluates the normalized cross tide and uses an analytic derivative bound for its timing allowance. The threshold comparison also requires the nominal score distribution.")),
                    Paragraph(Text("Independent replay https://github.com/the-omega-institute/trureturing-experiments/pull/1754"))),
                DescribeRole.Theorem)), []));
}
