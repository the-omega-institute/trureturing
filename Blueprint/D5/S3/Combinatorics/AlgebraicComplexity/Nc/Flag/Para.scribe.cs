using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Flag;

internal sealed class ParaDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Section \"Flat or contracting\": quadrangles in a metric on the matrices over F₂", H("Section \"Flat or contracting\": quadrangles in a metric on the matrices over F₂"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Flag/Para.add_cancel_left"),
                H("add_cancel_left"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("Definitions and lemmas for the proof of Theorem thm:alt (Paper/Alternative.lean). `nn w a W` is the paper's n_a(W) = |a, a+W|², `BB w a W W'` is its B_a(W, W'), and `X p q S` is the matrix p·dg(S)·q: the matrices `X p q S` for disjoint sets S, in one frame (p, q), are the transversal families (Nc/Flag/Transversal.lean).")))))));
}
