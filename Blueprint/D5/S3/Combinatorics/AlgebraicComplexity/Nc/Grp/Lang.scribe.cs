using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Grp;

internal sealed class LangDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Weighted lists of typed values", H("Weighted lists of typed values"),
        Blocks(
            Paragraph(Text("Programs of the tree machine whose values are encodings of typed values. `bindL`, `sumL`: weighted lists. `Does.appT`, `Does.lettT`, `foldT`: composition and folds with typed values.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Grp/Lang.foldTG"),
                H("foldTG"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("A deterministic fold with a typed state.")))))));
}
