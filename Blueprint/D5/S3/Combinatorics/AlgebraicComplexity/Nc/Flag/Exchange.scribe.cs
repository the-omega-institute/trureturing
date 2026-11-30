using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Flag;

internal sealed class ExchangeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Section \"Flat or contracting\", step \"Rank one\": vectors and matrices of rank one", H("Section \"Flat or contracting\", step \"Rank one\": vectors and matrices of rank one"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Flag/Exchange.row_ne_zero"),
                H("row_ne_zero"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("Linear algebra over F₂ for the proof of Theorem thm:alt (Paper/Alternative.lean). The matrix u xᵀ is `vecMulVec u x`. For nonzero u₁x₁ᵀ and u₂x₂ᵀ, the matrices W, u₁x₁ᵀ, u₂x₂ᵀ are transversal if and only if u₁, u₂ are independent modulo the column space of W, and x₁, x₂ modulo its row space (`transversal_vec_iff`). The lemma `connect` joins any two vectors outside a subspace of codimension at least 2 by steps x ↦ x + y with x, y independent modulo the subspace.")))))));
}
