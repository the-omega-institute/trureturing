using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Paper;

internal sealed class MeansDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The paper, section \"Prices are nonpositively curved\": means", H("The paper, section \"Prices are nonpositively curved\": means"),
        Blocks(
            Paragraph(Text("The subsection \"Means\". For n = 1, 2, … a function W n is a price on two sheets of ℤ² (the type Bool × ℤ × ℤ) with W n (P, P+g) ≤ Λ|g| on each sheet. The mean E is Cat.mean, the limit along a fixed free ultrafilter of the means over the windows; it is linear, positive and invariant under translations (Nc/Cat/Mean.lean).")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Paper/Means.lem_means_norm"),
                H("lem_means_norm"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("Lemma lem:means for the function N = meanNorm W.")))))));
}
