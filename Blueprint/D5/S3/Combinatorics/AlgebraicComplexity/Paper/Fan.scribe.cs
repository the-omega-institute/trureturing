using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Paper;

internal sealed class FanDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Window seminorm estimates", H("Window seminorm estimates"),
        Blocks(
            Paragraph(Text("Pass from individual fans to the sequence of seminorms and the four window estimates.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Paper/Fan.thm_cn"),
                H("thm_cn"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("**Paper: Theorem thm:cn.** \"Let x, v, m, z be points of a price with |xm|, |vm| ≤ D and |xv| = 2D. Then |zm|² ≤ ½|zx|² + ½|zv|² − D².\"")))))));
}
