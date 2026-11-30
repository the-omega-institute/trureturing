using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.NS1;

internal sealed class PostponeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Constants are postponed", H("Constants are postponed"),
        Blocks(
            Paragraph(Text("`WF` applied to (program, (argument, budgets)) has, as plain weighted sum, the sum of the weights of the runs whose names of constants are exactly the given budgets. Summed over all budgets with the powers of the constants this is the value of the program.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/NS1/Postpone.val_eq_sum_budg"),
                H("val_eq_sum_budg"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("**Lemma 1 (postponing).** The value of a list of runs is the sum, over all budgets, of the powers of the constants times the sums of the weights of the runs that use up the budgets.")))))));
}
