using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Paper;

internal sealed class LowDegChainsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The paper, proof of Lemma lem:lowdeg: chains", H("The paper, proof of Lemma lem:lowdeg: chains"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Paper/LowDegChains.lem_lowdeg_chains"),
                H("lem_lowdeg_chains"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("**Paper: proof of Lemma lem:lowdeg, the chain constants and the degree identity.** \"(g,1) = ∑_l λ_{g,l} x_l, (g,i) = ∑ κ_{g,g′,g″} ∑_{0<j<i} (g′,j)(g″,i−j) for i ≥ 2. These constants do not depend on i.\" Here (g,m+1) is the coefficient of degree m+1 of the gate along the line through the point u, which is the part of that degree at u.")))))));
}
