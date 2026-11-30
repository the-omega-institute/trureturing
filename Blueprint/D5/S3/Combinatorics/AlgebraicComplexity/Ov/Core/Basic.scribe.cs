using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Ov.Core;

internal sealed class BasicDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Restrictions and sums of restrictions: the basic calculus", H("Restrictions and sums of restrictions: the basic calculus"),
        Blocks(
            Paragraph(Text("Paper: the subsection \"Tensors\". `Restr s t` says that s is a restriction of t, and `SumRestr s b` that s is covered by the b k. Restriction is reflexive and transitive and compatible with products, powers, products of families and `push` (giving legs to parties); sums of restrictions can be substituted in one another and multiplied, and are compatible with the same operations.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Ov/Core/Basic.reindex"),
                H("reindex"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("The terms of a sum of restrictions may be renamed.")))))));
}
