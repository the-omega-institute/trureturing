using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Convexity;

internal sealed class FiniteBoxFeasibilityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite row selections admit a common correction exactly when their row weights satisfy a box bound.",
        H("Finite affine constraints in a coordinate box"),
        Blocks(
            Describe.Lean(DescribeId.Create("finite-box-row-choice-feasibility"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Convexity/FiniteBoxFeasibility.box_row_choice_iff"),
                H("A row-stochastic certificate for box feasibility"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Each row chooses one column. The cost of a selection is affine in "
                        + "the common correction, whose coordinates are bounded in absolute value. "
                        + "There is a correction satisfying all selections exactly when every "
                        + "row-stochastic weight matrix has a nonnegative box support bound.")),
                    Paragraph(Text(
                        "Shifting the box to nonnegative coordinates exposes the Farkas "
                        + "multipliers for the upper faces. Normalized weights on deterministic "
                        + "selections push forward to their row marginals. Conversely, a common "
                        + "correction bounds every weighted row cost through the support function "
                        + "of the box."))),
                DescribeRole.Theorem)),
        []));
}
