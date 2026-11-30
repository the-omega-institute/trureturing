using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Paper;

internal sealed class StatesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The paper, section \"Two crossing wires\": states", H("The paper, section \"Two crossing wires\": states"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Paper/States.lem_count"),
                H("lem_count"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("**Paper: Lemma lem:count.** \"There is κ > 0 with ln P(E) ≤ κ√E for all E and ln P(E) ≥ (κ − o(1))√E for E → ∞.\"")))))));
}
