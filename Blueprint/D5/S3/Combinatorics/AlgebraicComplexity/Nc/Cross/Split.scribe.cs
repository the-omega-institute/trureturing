using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Cross;

internal sealed class SplitDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Determinants that factor, and the expansion of `det [[X, AΛB],[B'ΛA', Y]]`", H("Determinants that factor, and the expansion of `det [[X, AΛB],[B'ΛA', Y]]`"),
        Blocks(
            Paragraph(Text("Rows and columns fall into two groups. For every set `T` of inner indices the expansion has a term `∏_T λ · α_T · β_T`, where `α_T` depends on `X, A, A'` and `β_T` on `Y, B, B'` only; it vanishes unless `T` has as many elements on the left as on the right.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Cross/Split.det_expand"),
                H("det_expand"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("Expansion of a determinant in the rows `λ_r v_r + e_r`.")))))));
}
