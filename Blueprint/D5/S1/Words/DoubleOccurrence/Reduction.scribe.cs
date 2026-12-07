using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.DoubleOccurrence;

internal sealed class ReductionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Words/DoubleOccurrence/Reduction.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Deleting a maximal mate pair characterizes recurrence index two.",
        H("Maximal Pair Deletion"),
        Blocks(
            Describe.Lean(DescribeId.Create("a-maximal-first-step"),
                DeclarationHandle.Create(Prefix + "indexTwo_iff_maximal_pair"), H("A maximal first step"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A reduction pair extends to a maximal pair of joined intervals. Enlarging the first step filters both copies of the whole pattern that remains, and filtering commutes with reversal."))), DescribeRole.Theorem))));
}
