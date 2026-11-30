using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Tow;

internal sealed class Load3Document : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The tower plan: the norms of the loads", H("The tower plan: the norms of the loads"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Tow/Load3.thm_tree_kappa"),
                H("thm_tree_kappa"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("**Paper: Theorem thm:tree, One stage.** \"κ_{j+1} ≤ κ_j/2 + c'|X^(j+1)|\", with ρ for 1/2, where 1 + 8C₁ ≤ ρ²h.")))))));
}
