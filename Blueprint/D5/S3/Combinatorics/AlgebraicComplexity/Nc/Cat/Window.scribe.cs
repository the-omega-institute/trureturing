using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Cat;

internal sealed class WindowDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Windows: clamping, the relative place in a window, and two elementary inequalities", H("Windows: clamping, the relative place in a window, and two elementary inequalities"),
        Blocks(
            Paragraph(Text("Helpers for the proof of Theorem thm:cn (Paper/Fan.lean); nothing here is about prices.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Cat/Window.sq_core"),
                H("sq_core"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("Squaring |rn²(L′ − L) + aL′| ≤ W, with 2L′(L′ − L) ≥ L′² − L², 1 − r ≤ 2θ and n²(L′² − L²) ≤ K: W² ≥ a²L′² + a·n²(L′² − L²) − 2aθK.")))))));
}
