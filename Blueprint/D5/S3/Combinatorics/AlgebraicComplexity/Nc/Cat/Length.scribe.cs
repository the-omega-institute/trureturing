using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Cat;

internal sealed class LengthDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Mean squares of prices on `ℤ²` give a length function with the crossing inequality", H("Mean squares of prices on `ℤ²` give a length function with the crossing inequality"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Cat/Length.len_q"),
                H("len_q"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("By the inequality of Cauchy and Schwarz the root mean square satisfies (Q), with the norms of differences for the distances.")))))));
}
