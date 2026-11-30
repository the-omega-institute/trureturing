using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Paper;

internal sealed class LengthsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The paper, subsection \"Lengths\": the remark on maps into price spaces, polynomial growth and rank one", H("The paper, subsection \"Lengths\": the remark on maps into price spaces, polynomial growth and rank one"),
        Blocks(
            Paragraph(Text("The third lemma of the subsection (lem:first) is in Paper/Groups.lean.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Paper/Lengths.lem_words"),
                H("lem_words"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("**Paper: Lemma lem:words.** \"For 1 ≤ k < n and nonzero ξ, ω the element of U_n with upper right block ξωᵀ and unit diagonal blocks has, in every length on U_n, length at most 18 ∑_j |x_j|.\"")))))));
}
