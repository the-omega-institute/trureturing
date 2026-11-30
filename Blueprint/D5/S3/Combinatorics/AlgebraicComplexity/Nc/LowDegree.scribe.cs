using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc;

internal sealed class LowDegreeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Low degree is fast (Lemma 1)", H("Low degree is fast (Lemma 1)"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/LowDegree.eval_one_line"),
                H("eval_one_line"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("A polynomial of degree at most `d` that is computed by an arithmetic circuit with `s` gates has, at every point, a value that is a sum over parse trees. A parse tree with `i` leaves reads `2 * i - 1` entries of fixed tables of the circuit and `i` coordinates of the point; only `i ≤ d` occurs.")))))));
}
