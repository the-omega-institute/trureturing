using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Paper;

internal sealed class GroupWindowsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The paper, section \"The contracting case: unitriangular groups\", from the first estimate on", H("The paper, section \"The contracting case: unitriangular groups\", from the first estimate on"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Paper/GroupWindows.thm_poincare_far"),
                H("thm_poincare_far"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("The proof of Theorem thm:poincare: \"If the windows of i, i′ do not meet and y is fixed by that of i, then the point nearest to y among those fixed by that of i′ is fixed by both. So this point can serve as v in the proof of Lemma lem:angle, with ζ = 0 and any c > 0, and gives |Q_iz Q_{i′}z|² ≤ r_i² + r_{i′}².\"")))))));
}
