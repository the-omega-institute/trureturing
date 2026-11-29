using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Gauge;

internal sealed class ThreeContrastGridRadiusDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Gauge/ThreeContrastGridRadius";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How closely can grid-valued corrections track three contrasts whose sum is zero?",
        H("The sharp uniform radius for three calibrated contrasts"),
        Blocks(
            Paragraph(Text("Three cyclic calibration corrections sum to zero. With positive step " +
                "q, their grid indices must be integers that also sum to zero. The error is the " +
                "largest absolute coordinate difference between a desired correction and its grid " +
                "approximation.")),
            Describe.Lean(DescribeId.Create("three-contrast-grid-radius"),
                DeclarationHandle.Create(Module + ".covers_iff"), H("Exact uniform covering radius"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A real radius r covers every real zero-sum correction exactly " +
                    "when r is at least two thirds of q. Divide by q. The integer interval about each " +
                    "coordinate of radius two thirds is nonempty. The three lower endpoints sum " +
                    "to an integer strictly below one, and the upper endpoints sum to an integer " +
                    "strictly above minus one. The intervals therefore contain a zero-sum choice. " +
                    "The normalized triple (1/3, 1/3, −2/3) admits no smaller radius: its first " +
                    "two indices would have to vanish, forcing the last to vanish too."))))),
        []));
}
