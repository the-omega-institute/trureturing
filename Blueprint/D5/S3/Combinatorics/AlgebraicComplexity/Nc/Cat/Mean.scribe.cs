using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Cat;

internal sealed class MeanDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Means over large windows", H("Means over large windows"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Cat/Mean.nm_shift"),
                H("nm_shift"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("Windows: two sheets (`Bool`), `0 ≤ i < n²`, `0 ≤ k < n`. `mean f` is the limit (along an ultrafilter) of the means of `f n` over the `n`-th window: a positive linear functional on bounded functions, invariant under translations, with the inequality of Cauchy and Schwarz.")))))));
}
