using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Gauge;

internal sealed class ThreeGaugeCycleBoundsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Gauge/ThreeGaugeCycleBounds";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which inequalities decide whether common offsets can center three gauge readings?",
        H("The five cycle bounds for three gauge contrasts"),
        Blocks(
            Paragraph(Text("A common shift of all readings leaves their differences unchanged. " +
                "Fix the third offset at zero and subtract offsets x and y from the first two " +
                "readings. Six real numbers specify the directed contrasts. In the application " +
                "these are maxima over the allowed correlated inputs.")),
            Describe.Lean(DescribeId.Create("three-gauge-cycle-bounds"),
                DeclarationHandle.Create(Module + ".canCenter_iff_cycleBounds"),
                H("Feasibility of a common pair of offsets"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any real target r, a single pair of offsets bounds all " +
                    "six shifted contrasts by r exactly when the sum on each opposite pair is " +
                    "at most 2r and the sum on each directed three-cycle is at most 3r. " +
                    "Adding the inequalities around a cycle cancels its offsets. Conversely, " +
                    "the proof selects x as the maximum of its two lower bounds, then selects " +
                    "y in the same way. The five inequalities ensure both offsets also meet " +
                    "the upper bounds."))))),
        []));
}
