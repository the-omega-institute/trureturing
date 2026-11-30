using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Tow;

internal sealed class NetDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The tower plan: nodes, moves, targets", H("The tower plan: nodes, moves, targets"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Tow/Net.zp_eq"),
                H("zp_eq"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("Every channel has a target: what becomes of its units. `done`: they stay between a node and its parent; `edge j e`: units of stage `j` on the edge `e`; `nxt x`: given in the relay `x`; `seg …`: end segments on a pair of a vertex.")))))));
}
