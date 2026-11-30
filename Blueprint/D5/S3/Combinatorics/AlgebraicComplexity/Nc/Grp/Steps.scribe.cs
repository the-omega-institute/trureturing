using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Grp;

internal sealed class StepsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sums over contents, one step after the other", H("Sums over contents, one step after the other"),
        Blocks(
            Paragraph(Text("A step writes the cells of a set `wr`: it chooses `ω`, with a weight, and the contents of the cells, both as functions of the cells written before. The sum, over all contents of the cells, of the product of the factors of the steps is the sum over all executions.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Grp/Steps.seq_of"),
                H("seq_of"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("A criterion for `Seq`.")))))));
}
