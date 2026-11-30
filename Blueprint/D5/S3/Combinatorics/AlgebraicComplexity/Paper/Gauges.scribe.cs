using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Paper;

internal sealed class GaugesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The paper, section \"Tensors, prices and duality\": gauges and duality", H("The paper, section \"Tensors, prices and duality\": gauges and duality"),
        Blocks(
            Paragraph(Text("The subsection \"Gauges\": Proposition prop:gauge and Theorem thm:duality, with the steps of their proofs. Both proofs are carried out in the commutative monoid of the classes of tensors (Ov.Duality.Cls) with its covering relation.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Paper/Gauges.thm_duality"),
                H("thm_duality"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("**Paper: Theorem thm:duality.** \"Let C ≠ 0 and A_1, …, A_r be tensors on I, not all A_β zero, and suppose that every spectral point satisfies φ(C) ≤ max φ(A_β). Then for every ε > 0 and all large N, the power C^N is covered by at most 2^(εN) products of N factors from A_1, …, A_r.\" The family is indexed by any finite type B.")))))));
}
