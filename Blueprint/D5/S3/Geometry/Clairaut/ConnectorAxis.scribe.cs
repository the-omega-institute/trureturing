using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Clairaut;

internal sealed class ConnectorAxisDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Directed axis of coalescing normal marks.",
        H("Directed axis of coalescing normal marks"),
        Blocks(Describe.Lean(
            DescribeId.Create("result"),
            DeclarationHandle.Create("D5/S3/Geometry/Clairaut/ConnectorAxis.smooth_axis_of_prefix_normal_marks"),
            H("Directed axis of coalescing normal marks"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/LieTheory/omegainstitute2026quantumgeometry")),
            Blocks(Paragraph(Text("The two unit normal marks share a base value on the full zero-scale face."
                + " Their signed latitude difference factors by the scale with a nonzero"
                + " coefficient. The cosine at the regular base makes the leading real coordinate"
                + " of their difference nonzero. Differentiating the unit condition makes the"
                + " relative leading displacement purely imaginary in the starting normal frame."
                + " Its normalization gives the smooth axis and agrees with the directed axis at"
                + " positive scales."))),
            DescribeRole.Theorem))));
}
