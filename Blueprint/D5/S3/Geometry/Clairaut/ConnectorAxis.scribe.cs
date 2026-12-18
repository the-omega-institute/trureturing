using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Clairaut;

internal sealed class ConnectorAxisDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Transverse axis of coalescing angular marks.",
        H("Transverse axis of coalescing angular marks"),
        Blocks(Describe.Lean(
            DescribeId.Create("result"),
            DeclarationHandle.Create("D5/S3/Geometry/Clairaut/ConnectorAxis.smooth_axis_of_prefix_normal_marks"),
            H("Transverse axis of coalescing angular marks"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/LieTheory/omegainstitute2026quantumgeometry")),
            Blocks(Paragraph(Text("Two pure imaginary unit angular marks have a jointly smooth divided"
                + " displacement with nonzero collapse value. Their normalized angular cross product,"
                + " left-translated by the initial Gauss normal, extends smoothly across collapse."
                + " Its orientation comes from multiplying the left-translated meridian and positive"
                + " azimuth tangents. For positive scale, the resulting axis is pure imaginary and"
                + " has norm one."))),
            DescribeRole.Theorem))));
}
