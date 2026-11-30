using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Cross;

internal sealed class PsiDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The determinant `Ψ`", H("The determinant `Ψ`"),
        Blocks(
            Paragraph(Text("Four sites `a, b, c, d`; a word at a site is a pair (rows, columns) of tuples of natural numbers. `Ψ` is the determinant of a matrix over `ℤ[x]`, `y = x²`, with the blocks (rows `a, d | c, b`, columns `a, d | c, b`) `ad: C`, `cb: -(y-1)C`, `ac: Λ`, `ab: (y-1)ΛB`, `dc: BᵀΛ`, `db: -Λ`, and minus the transposes.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Cross/Psi.dvd_det_sub"),
                H("dvd_det_sub"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("Congruent matrices have congruent determinants.")))))));
}
