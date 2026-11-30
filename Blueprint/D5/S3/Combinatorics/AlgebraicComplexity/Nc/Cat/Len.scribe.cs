using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Cat;

internal sealed class LenDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Length functions on `ℤ²` with the crossing inequality", H("Length functions on `ℤ²` with the crossing inequality"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Cat/Len.abs_sub_le"),
                H("abs_sub_le"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("`Len N`: an even subadditive function on `ℤ²` with the inequality (Q). Its homogeneous version satisfies (Q), too. (That a homogeneous one satisfies the law of the parallelogram is Lemma lem:means, in Paper/Means.lean.)")))))));
}
