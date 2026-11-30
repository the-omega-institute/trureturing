using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Acc;

internal sealed class CompKDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Values of formulas with named constants", H("Values of formulas with named constants"),
        Blocks(
            Paragraph(Text("`KV θ κ S F x w c`: all runs of the formula `F` at `x` stop; the accepting ones have cost at most `c` and use names of constants in `S`; with the constants `κ` the sum of their weights is `w`.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Acc/CompK.run"),
                H("run"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("Apply a program that is the value of a formula.")))))));
}
