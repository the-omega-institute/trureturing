using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Huang;

internal sealed class Q9IntegerBallOrbitDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9IntegerBallOrbit";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The integer ball obstruction at every quartet of the nine-cube",
        H("Signed transport along the coordinate permutations"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("q9-integer-ball-orbit"),
                DeclarationHandle.Create(Module + ".centered_weight21_obstruction"),
                H("Every rank-four center has the same obstruction"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The word at a quartet is obtained by applying the signed lower "
                        + "boundary and then the signed upper boundary to the indicator "
                        + "of the quartet, and subtracting three copies of that indicator.")),
                    Paragraph(Text(
                        "Swapping adjacent coordinates changes the sign of a basis word "
                        + "exactly when both coordinates are occupied. The resulting signed "
                        + "permutation commutes with both boundaries and preserves vacant facets. "
                        + "Moving each occupied coordinate left across vacant coordinates takes "
                        + "any quartet to the first four axes and preserves the phase at its center.")),
                    Paragraph(Text(
                        "Two ternary integer fillings with equal signed lower boundary and "
                        + "a vacant facet at each quintet therefore cannot differ modulo "
                        + "three by the centered word with either common sign. Swapping the two "
                        + "fillings negates the difference while retaining all hypotheses."))),
                DescribeRole.Theorem)),
        []));
}
