using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Compositions.ElizaldeDeutsch;

internal sealed class CoefficientsDocument : IScribeDocumentDefinition
{

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite coefficient recurrences.",
        H("Finite coefficient recurrences"),
        Blocks(
            Describe.Lean(DescribeId.Create("main"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Compositions/ElizaldeDeutsch/Coefficients.pairCoeff_recurrence"),
                H("Finite coefficient recurrences"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Deleting a corner pair shifts total size by a+b and degree by one when the coordinates differ. For a chain missing the corner, the two smaller rectangles cover the remaining possibilities, and their overlap is the rectangle with both bounds reduced."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("middle-recurrence"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Compositions/ElizaldeDeutsch/Coefficients.m_recurrence"),
                H("Bounded increasing middle lists"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For 1 ≤ a < b, removing both endpoints shifts the total size by a+b and degree by one. "
                    + "Lists that omit an endpoint belong to the union of the two narrowed intervals. "
                    + "An empty interval admits the empty list, and a diagonal interval admits exactly the repeated copies of its endpoint."))),
                DescribeRole.Theorem))));
}
