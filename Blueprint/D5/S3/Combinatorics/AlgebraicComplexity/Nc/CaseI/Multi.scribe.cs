using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.CaseI;

internal sealed class MultiDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Multilinear parts of circuits", H("Multilinear parts of circuits"),
        Blocks(
            Paragraph(Text("Variables (a, t), a < k (blocks), t ∈ T. `cf S P x` is the coefficient of the product of the variables (a, x a), a ∈ S, in P. If a circuit with s gates computes P, then the part of P that is linear in each of the k blocks is a sum, over the sets A of blocks with k/3 ≤ |A| ≤ 2k/3 and the gates, of products of a function of the x a, a ∈ A, and a function of the other x a.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/CaseI/Multi.dec_gate"),
                H("dec_gate"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("The induction for one gate.")))))));
}
