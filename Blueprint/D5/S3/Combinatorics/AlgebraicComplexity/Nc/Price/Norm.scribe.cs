using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Price;

internal sealed class NormDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Norms of loads", H("Norms of loads"),
        Blocks(
            Paragraph(Text("For the proof of Theorem thm:laws (`Paper/Laws.lean`): the norms ‖n‖² = Σ n_e²/α e of loads, and, if Σ_e α e·w(e)² ≤ Σ_ν β ν·w(ν)², a new load of norm ≤ (1+η)·S·R that costs at least as much as S times an old load of norm ≤ R.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Price/Norm.exists_load"),
                H("exists_load"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("One price: if Σα·w² ≤ Σβ·w′² and ‖n‖ ≤ R, then for S large (S·η·R ≥ ‖1‖) there is a natural load x with ‖x‖ ≤ (1+η)·S·R and Σ S·n·w ≤ Σ x·w′.")))))));
}
