using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress;

internal sealed class SharedContrastCapacityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/SharedContrastCapacity.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Convexity/auriclexa2026sharedangularcapacity");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sharp masked angular contrast",
        H("Sharp masked angular contrast"),
        Blocks(
            Result("anchored-contrast-closed", "anchored_contrast_closed", "The fixed-table contrast has both endpoints",
                "At fixed original marginals and equal independently masked histograms, a prescribed signed contrast is attainable exactly when the corresponding movement lies in the interval set by the six entries of the starting table."),
            Result("anchored-contrast-open", "anchored_contrast_open", "Strictly positive comparisons give the open interval",
                "A positive starting table and a positive comparison table give strict bounds in the same physical experiment."),
            Result("contrast-maximum", "contrast_maximum", "The attainable absolute maximum",
                "With no fixed starting table, the maximum absolute shared-reference contrast equals sixteen fifths of the smallest involved marginal mass."),
            Result("contrast-unattained-supremum", "contrast_strict_supremum", "The supremum for positive tables",
                "For positive marginals and positive preparations, the same bound is the supremum. Every attainable gain is strictly smaller."))));

    private static DocumentBlock Result(string id, string declaration, string title, string summary) =>
        Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create(Module + declaration),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromLiterature(Source),
            Blocks(Paragraph(Text(summary))),
            DescribeRole.Theorem);
}
