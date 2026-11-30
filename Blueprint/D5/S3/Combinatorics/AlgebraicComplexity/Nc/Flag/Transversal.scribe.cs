using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Flag;

internal sealed class TransversalDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Section \"Flat or contracting\": transversal matrices", H("Section \"Flat or contracting\": transversal matrices"),
        Blocks(
            Paragraph(Text("\"We call W₁, W₂, … transversal if both their column spaces and their row spaces are independent.\" The theorem `transversal_iff` says that this holds if and only if, for some invertible p and q, W_k = p·dg(S_k)·q with disjoint sets S_k.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Flag/Transversal.transversal_iff"),
                H("transversal_iff"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("Matrices are transversal if and only if in some frame (p, q) they are diagonal, with entries 0 and 1 and with disjoint supports.")))))));
}
