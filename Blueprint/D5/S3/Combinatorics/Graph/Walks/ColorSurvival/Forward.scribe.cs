using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Walks.ColorSurvival;

internal sealed class ColorSurvivalForwardDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Walks/ColorSurvival/Forward";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Uniform-neighbor survival is a linear readout of local profile frequencies.",
        H("Walk probabilities and profile frequencies"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("color-survival-walk-ratio"),
                DeclarationHandle.Create(Module + ".probability_eq_walk_ratio"),
                H("Survival as a ratio of walk counts"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "In a finite simple d-regular graph, for each starting color and length t, "
                    + "the ratio sums over all vertices of the starting color. The numerator counts "
                    + "length-t walks of the original graph whose visited vertices all have the starting color. The denominator "
                    + "counts all length-t walks from those starts, with arbitrary endpoints and revisits. "
                    + "For positive degree and a nonempty starting class every such unrestricted walk "
                    + "has the same probability."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("color-survival-exists-feasible-probability"),
                DeclarationHandle.Create(Module + ".exists_feasible_probability"),
                H("From graphs to rational profiles"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Every nonempty finite simple regular graph of degree d > 0 with equal-sized color "
                    + "classes induces feasible rational frequencies at every natural length t. "
                    + "A profile records the vertex color, the monochromatic walk counts at all lengths "
                    + "from zero to t, and the number of neighbors of each walk-count type. "
                    + "Frequencies are nonnegative, each color has mass one half, and symmetry of edges "
                    + "balances the two directed stub masses between each pair of types. "
                    + "The linear readout of these frequencies is the uniform-neighbor survival pair."))),
                DescribeRole.Theorem))));
}
