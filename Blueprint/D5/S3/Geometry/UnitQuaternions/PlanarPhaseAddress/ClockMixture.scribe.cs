using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress;

internal sealed class AngularClockMixtureDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/ClockMixture.";
    private static readonly LibraryNoteRef Manuscript =
        LibraryNoteRef.Create("D5/L/ContinuousObservables/auriclexa2026angularclockmixture");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sharing a signed zero clock across two angular readings",
        H("Sharing a signed zero clock across two angular readings"),
        Blocks(
            Result("clocked-phase-contrast", "actual_spatial_clock_contrast", "The three branches give the signed two-port contrast",
                "A common angular reference cancels from the two-port phase product. The six-cell variation selects the real characteristic factors for direct sharing, sign reversal, and independent redraw."),
            Result("interior-ray-readout", "interior_reading", "The detector averages rays inside the recorded cells",
                "Each preparation gives full probability to the interiors of its recorded cells. Both ports share the trial reference and use the common clock assignment. Integrating over rays yields the finite cell reading."),
            Result("three-prime-jumps", "actual_detector_jumps", "Prime-two jumps give the sharing ratios",
                "The base, plus and minus traces have jumps in the ratio one to the sign-reversed weight to the direct weight. A differentiable gain multiplies each jump by its value at the shared dial setting. The base jump is nonzero under the gain and variation assumptions, so the ratios identify the weights."),
            Result("six-contrast-settings", "six_setting_contrasts", "Six raw contrast settings",
                "A single scale multiplies the six setting means. A preparation-independent additive offset cancels from each contrast."),
            Result("six-delay-inversion", "actual_finite_identification", "Six population means identify the weights",
                "The movement preserves both original marginals. A nonzero gain and movement give a nonzero base contrast. Dividing by that reading gives three individual trace values, followed by two readings that isolate the sum and difference of the sharing probabilities."),
            Result("six-delay-error", "actual_six_readings_robust", "Errors from six estimated means stay within the stated bounds",
                "If each raw mean has absolute error at most one ten-thousandth of the true baseline magnitude, the direct and sign-reversed errors are below 0.00267 and the redraw error is below 0.00175."))));

    private static DocumentBlock Result(string id, string declaration, string title, string content) =>
        Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create(Module + declaration),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromLiterature(Manuscript),
            Blocks(Paragraph(Text(content))),
            DescribeRole.Theorem);
}
