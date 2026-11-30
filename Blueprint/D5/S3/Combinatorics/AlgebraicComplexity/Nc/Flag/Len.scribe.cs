using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Flag;

internal sealed class LenDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Length functions on a group, matrices over F₂ and averages over pairs of invertible matrices", H("Length functions on a group, matrices over F₂ and averages over pairs of invertible matrices"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Flag/Len.DM_dg_le"),
                H("DM_dg_le"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("Length functions on a group, matrices over F₂ and averages over pairs of invertible matrices")))))));
}
