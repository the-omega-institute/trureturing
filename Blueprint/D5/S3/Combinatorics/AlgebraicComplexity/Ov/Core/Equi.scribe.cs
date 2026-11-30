using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Ov.Core;

internal sealed class EquiDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Equivalence of tensors", H("Equivalence of tensors"),
        Blocks(
            Paragraph(Text("The paper identifies tensors that are restrictions of one another (in the subsection \"Tensors\"). Here they are called equivalent, `Equi`, and this file has the laws of products, powers, products of families and `push` (giving legs to parties) up to equivalence.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Ov/Core/Equi.push_kpow"),
                H("push_kpow"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("Giving legs away, for a power.")))))));
}
