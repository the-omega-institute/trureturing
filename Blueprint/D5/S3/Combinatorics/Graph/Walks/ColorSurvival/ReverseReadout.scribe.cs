using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Walks.ColorSurvival;

internal sealed class ColorSurvivalReverseReadoutDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every feasible rational profile weighting is attained by a balanced graph.",
        H("From rational profiles to walk probabilities"),
        Blocks(Describe.Lean(
            DescribeId.Create("color-survival-exists-probability-of-feasible"),
            DeclarationHandle.Create(
                "D5/S3/Combinatorics/Graph/Walks/ColorSurvival/ReverseReadout.exists_probability_of_feasible"),
            H("Exact rational realization"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "At every natural horizon and positive degree, a feasible rational profile weighting "
                + "has the survival readout of a nonempty finite simple d-regular graph with a "
                + "balanced two-coloring. A common denominator gives integer multiplicities. "
                + "The degree and reciprocity constraints give the prescribed neighbor counts. "
                + "Induction on the walk length recovers the recorded counts, and the realized "
                + "profile frequencies are exactly the initial weights."))),
            DescribeRole.Theorem))));
}
