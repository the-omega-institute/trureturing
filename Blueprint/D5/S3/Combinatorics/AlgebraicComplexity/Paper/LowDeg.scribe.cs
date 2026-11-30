using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Paper;

internal sealed class LowDegDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The paper, section \"One scale is all scales\": low degree is fast", H("The paper, section \"One scale is all scales\": low degree is fast"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Paper/LowDeg.lem_lowdeg"),
                H("lem_lowdeg"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("**Paper: Lemma lem:lowdeg.** \"Let a polynomial over R in variables (place, symbol), with n places, have a circuit with S gates. A program of size O(log S + log n + d), with O((S+n)³) constants, has as value the sum of its parts of degree at most d at the code of the word of every z with |z| < n, in (d+|z|+1)(log(S+n+d))^O(1) steps. All its runs halt, and it names only constants, not powers.\" The bound on the height of the trie, O(log S + log n), is the one that Lemma lem:circuit needs.")))))));
}
