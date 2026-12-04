using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FiniteGeometry.BinaryHyperplaneSections;

internal sealed class BinarySectionSpanningFociDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SpanningFoci.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/kurz2026alphapoints");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The nonfocal bound for a spanning focal set.",
        H("The nonfocal bound for a spanning focal set"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("spanningfoci-nonfocal-ge-44-of-spanning"), DeclarationHandle.Create(Prefix + "nonfocal_ge_44_of_spanning"),
                H("Nonfocal ge 44 of spanning"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("A six-dimensional section whose foci span it has at least 44 nonfocal points."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("spanningfoci-focus-span-of-card-ge-22"), DeclarationHandle.Create(Prefix + "focus_span_of_card_ge_22"),
                H("Focus span of card ge 22"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("If there are at least 22 foci, their span is a beta-flat."))),
                DescribeRole.Theorem))));
}
