using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.EdgeColouring.OddLexCycle;

internal sealed class OddLexCycleCycleTemplateDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/CycleTemplate.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/banerjee2026oddlex");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A four-color sequence gives a proper total coloring at every odd cycle length at least three.",
        H("Four colors on an odd cycle"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("template-colors"),
                DeclarationHandle.Create(Owner + "template_colors"),
                H("The vertex, edge, and missing colors"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For n = 2k+3, label the colors one through four. The vertex sequence is (2,4,1,(2,1)^k), the forward-edge sequence is (1,2,3,(4,3)^k), and the missing-color sequence is (4,3,4,(1,2)^k). Subtract one from each label to obtain its Fin 4 value. At each index the two incident edge colors and vertex color are distinct, and the missing color is their unique complement."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("oddcycletotal"),
                DeclarationHandle.Create(Owner + "oddCycleTotal"),
                H("The total coloring on the cycle"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("This proper total coloring uses the same sequences for k = 0 and for k > 0."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("oddcycletotal-avd"),
                DeclarationHandle.Create(Owner + "oddCycleTotal_avd"),
                H("Distinguishing neighbors in the cycle"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("When k > 0, each pair of consecutive missing colors differs, including at the wrap from the last index to the first. This proves AVD at all odd lengths at least five."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("lex-cycle-lower-bound"),
                DeclarationHandle.Create(Owner + "lex_cycle_lower_bound"),
                H("The lower bound from a maximum-degree fiber"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every nonempty finite base and every n ≥ 3, each vertex over a maximum-degree base vertex has degree nΔ(G)+2. A cycle edge joins two such vertices. With at most nΔ(G)+3 colors both sets would exhaust the same palette, so at least nΔ(G)+4 are needed."))),
                DescribeRole.Theorem)),
        []));
}
