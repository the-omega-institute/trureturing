using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Paper;

internal sealed class GridsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The paper, section \"The flat case\": sums over bits as permanents", H("The paper, section \"The flat case\": sums over bits as permanents"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Paper/Grids.cor_clauses"),
                H("cor_clauses"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("**Paper: Corollary cor:clauses.** \"Let 2 ≠ 0 in k. A clause sum with N literals in all, whose weights are constants or variables, is the permanent of an S×S matrix, S ≥ 3N, with entries that are affine in one variable each.\"")))))));
}
