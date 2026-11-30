using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.NS1;

internal sealed class InterpDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An interpreter that counts the names of constants", H("An interpreter that counts the names of constants"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/NS1/Interp.AZ_ev"),
                H("AZ_ev"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("`IF` is a formula of the language that evaluates formulas; instead of multiplying by a named constant it subtracts 1 from a budget. `WF` also checks that in the end the budgets are used up. These formulas are plain: they use no named constants.")))))));
}
