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
            Blocks(Paragraph(Text("Take a positive integer n. The starting latitude, the first angular mark"
                + " and the divided angular displacement are jointly C^n at collapse. Both angular"
                + " marks are pure imaginary unit quaternions nearby, and their difference is the"
                + " scale times the divided displacement, which is nonzero at collapse."
                + " At positive scale, let d be the imaginary part of the first angular mark times"
                + " the second, and N₀ the starting Gauss normal. The signed axis is minus"
                + " star(N₀) times d divided by its norm. It is the ordered quaternion product of"
                + " the left-translated latitude and positive azimuth tangents. It is pure imaginary,"
                + " has norm one and extends jointly C^n across collapse."))),
            DescribeRole.Theorem))));
}
