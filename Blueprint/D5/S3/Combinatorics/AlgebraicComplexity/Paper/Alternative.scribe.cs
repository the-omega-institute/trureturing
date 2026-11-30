using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Paper;

internal sealed class AlternativeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The paper, section \"Flat or contracting\"", H("The paper, section \"Flat or contracting\""),
        Blocks(
            Paragraph(Text("The definitions, then the steps of the proof of Theorem thm:alt in the order of the paper, then the theorem. The paper's n_a(W) = |a, a+W|² is `nn w a W`, its B_a(W, W') is `BB w a W W'`, D(r)² is `meanSq w r`, and u xᵀ is `vecMulVec u x`.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Paper/Alternative.thm_alt"),
                H("thm_alt"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("**Paper: Theorem thm:alt.** \"One of the two cases occurs.\"")))))));
}
