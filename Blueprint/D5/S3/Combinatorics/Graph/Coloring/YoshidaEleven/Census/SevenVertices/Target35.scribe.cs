using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SevenVertices;

internal sealed class YoshidaElevenTarget35Document : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/yoshida2026targetramsey");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The six-edge census graph `F??Fw` has ordinary and target Ramsey numbers eleven.",
        H("Ramsey numbers of the graph `F??Fw`"),
        Blocks(Describe.Lean(
            DescribeId.Create("target35-exact"),
            DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SevenVertices/Target35.exact"),
            H("Exact forcing orders for `F??Fw`"),
            StatementSource.FromAuthor(Disp(new Formula.Logic(
                RamseyNumber("R"), FormulaLogicOperator.And, RamseyNumber("TR")))),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text(
                    "A red-blue coloring of the complete graph on eleven vertices has a vertex of degree at " +
                    "least six in one color. Choose a six-edge monochromatic star at such a vertex. After each " +
                    "choice, exclude its center from subsequent copies and choose the next smaller monochromatic " +
                    "star in the remaining vertices.")),
                Paragraph(Text(
                    "On ten vertices, color two disjoint five-vertex cliques red and color the cut blue. Each " +
                    "vertex has at most five neighbors of either color. Restricting this coloring to smaller " +
                    "hosts still excludes a monochromatic six-edge star.")),
                Paragraph(Text(
                    "Certificate source " +
                    "https://github.com/the-omega-institute/trureturing/issues/43919#issuecomment-7675877772"))),
            DescribeRole.Theorem))));

    private static Formula RamseyNumber(string name) =>
        new Formula.Relation(
            new Formula.FunctionCall(FormulaIdentifier.Create(name), [FormulaDsl.Id("G")]),
            FormulaRelationOperator.Equal,
            D(1, 1));
}
