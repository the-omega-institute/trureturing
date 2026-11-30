using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Paper;

internal sealed class GroupsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Unitriangular group estimates", H("Unitriangular group estimates"),
        Blocks(
            Paragraph(Text("Use the Poincaré estimates for the action to obtain the contracting-case bound.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Paper/Groups.thm_poincare"),
                H("thm_poincare"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("**Paper: Theorem thm:poincare.** \"There are u ≥ 2 and C₀ such that for every l ≥ 2, h = lu, and every price on U_h, E_{g,k}|k,gk|² ≤ C₀ ∑_{j<h−1} E_k|k,x_jk|².\" In the proof Z = L²(U_h,Y) has the sum for the mean; this scales all distances by one factor. C₀ = 32C(2u)/(1−2c).")))))));
}
