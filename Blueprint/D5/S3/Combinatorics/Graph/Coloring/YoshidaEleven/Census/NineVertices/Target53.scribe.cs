using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices;

internal sealed class YoshidaElevenTarget53Document : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/yoshida2026targetramsey");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The six-edge census graph `H??G?Fo` has ordinary and target Ramsey numbers eleven.",
        H("Ramsey numbers of the graph `H??G?Fo`"),
        Blocks(Describe.Lean(
            DescribeId.Create("target53-exact"),
            DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target53.exact"),
            H("Exact forcing orders for `H??G?Fo`"),
            StatementSource.FromAuthor(Disp(new Formula.Logic(
                RamseyNumber("R"), FormulaLogicOperator.And, RamseyNumber("TR")))),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text(
                    "The certificate uses the label `H??CA?{`. A checked vertex permutation identifies that " +
                    "graph with the census graph `H??G?Fo`.")),
                Paragraph(Text(
                    "Normalize the first eight vertices up to vertex relabeling and color exchange using the " +
                    "6,178 catalog representatives. Each branch extends its host by one vertex. A checked chain " +
                    "covers the incident masks that agree with its occupied edges, and the checker certifies " +
                    "that every incident mask is covered. The checked pattern table has 7,028 entries at order " +
                    "nine, 61 at order ten, and eight at order eleven. A chain on a smaller host lifts through the remaining " +
                    "vertex inclusions.")),
                Paragraph(Text(
                    "The ten-vertex coloring with red graph `I~~~~{???` has vertex classes of sizes eight " +
                    "and two. Checking the capacities and edge colors of every assignment to these classes " +
                    "excludes an ordinary monochromatic copy in either color. Restricting the coloring gives " +
                    "the lower bound at every smaller positive order.")),
                Paragraph(Text(
                    "The two least positive forcing orders also equal eleven under the certificate label. " +
                    "The order-eleven target-forcing claims come from `Target53.evidence_exact` for `H??CA?{` " +
                    "and `Target53.exact` for `H??G?Fo`. For every host of order at least eleven, " +
                    "`YoshidaEleven.targetForces_of_le` from `ForcingExtension.lean` gives target forcing for " +
                    "both labels by restricting the coloring to eleven vertices and lifting the resulting chain " +
                    "along the inclusion.")),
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
