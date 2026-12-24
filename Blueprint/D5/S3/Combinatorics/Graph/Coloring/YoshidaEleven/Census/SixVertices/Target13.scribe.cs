using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices;

internal sealed class YoshidaElevenTarget13Document : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/yoshida2026targetramsey");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The six-edge census graph `ECSw` has ordinary and target Ramsey numbers eleven.",
        H("Ramsey numbers of the graph `ECSw`"),
        Blocks(Describe.Lean(
            DescribeId.Create("target13-exact"),
            DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SixVertices/Target13.exact"),
            H("Exact forcing orders for `ECSw`"),
            StatementSource.FromAuthor(Disp(new Formula.Logic(
                RamseyNumber("R"), FormulaLogicOperator.And, RamseyNumber("TR")))),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text(
                    "The certificate uses the label `ECqg`. A checked vertex permutation identifies that graph " +
                    "with the census graph `ECSw`.")),
                Paragraph(Text(
                    "Normalize the first eight vertices up to vertex relabeling and color exchange using the " +
                    "6,178 catalog representatives. Each branch extends its host by one vertex. A checked chain " +
                    "covers the incident masks that agree with its occupied edges, and the checker certifies " +
                    "that every incident mask is covered. A chain on a smaller host lifts through the remaining " +
                    "vertex inclusions.")),
                Paragraph(Text(
                    "The ten-vertex coloring with red graph `I~{?GKF@w` excludes an ordinary monochromatic copy in " +
                    "either color. Restricting this coloring gives the lower bound at every smaller positive " +
                    "order.")),
                Paragraph(Text(
                    "Certificate source " +
                    "https://github.com/the-omega-institute/trureturing/issues/43919#issuecomment-7676037028"))),
            DescribeRole.Theorem))));

    private static Formula RamseyNumber(string name) =>
        new Formula.Relation(
            new Formula.FunctionCall(FormulaIdentifier.Create(name), [FormulaDsl.Id("G")]),
            FormulaRelationOperator.Equal,
            D(1, 1));
}
