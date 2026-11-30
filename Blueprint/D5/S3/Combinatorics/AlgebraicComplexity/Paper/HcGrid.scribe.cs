using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Paper;

internal sealed class HcGridDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The paper, appendix \"All fields and the Hamiltonian cycle polynomial\": grids as Hamiltonian cycles", H("The paper, appendix \"All fields and the Hamiltonian cycle polynomial\": grids as Hamiltonian cycles"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Paper/HcGrid.cor_clauses_hc"),
                H("cor_clauses_hc"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("\"With HC in place of PERM, the corollary on clause sums holds in every characteristic.\"")))))));
}
