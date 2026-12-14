using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.NineVertices;

internal sealed class YoshidaElevenTarget52Document : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/yoshida2026targetramsey");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The six-edge census graph `H??E@GW` has ordinary and target Ramsey numbers eleven.",
        H("Ramsey numbers of the graph `H??E@GW`"),
        Blocks(Describe.Lean(
            DescribeId.Create("target52-exact"),
            DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target52.exact"),
            H("Exact forcing orders for `H??E@GW`"),
            StatementSource.FromAuthor(Disp(new Formula.Logic(
                RamseyNumber("R"), FormulaLogicOperator.And, RamseyNumber("TR")))),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text(
                    "The graph is the disjoint union of three two-edge paths. A checked vertex permutation " +
                    "identifies the certificate graph `H??E@_K` with the census graph `H??E@GW`.")),
                Paragraph(Text(
                    "In Yoshida’s Definition 1.1, each link is monochromatic and has one more edge than the " +
                    "previous link. Each link embeds into the next, and the last is isomorphic to the target. " +
                    "The links are pairwise edge-disjoint and can use different colors.")),
                Paragraph(Text(
                    "Normalize the first eight vertices up to vertex relabeling and color exchange using the " +
                    "6,178 catalog representatives. Each branch extends its host by one vertex. A checked chain " +
                    "covers the incident masks that agree with its occupied edges, and the checker certifies " +
                    "that every incident mask is covered. The certificate checks 3,560 chain patterns on nine " +
                    "vertices, 1,006 on ten, and 63 on eleven. A chain on a smaller host lifts through the " +
                    "remaining vertex inclusions.")),
                Paragraph(Text(
                    "The ten-vertex coloring with red graph `I~~~~{??G` has vertex classes of sizes eight " +
                    "and two. Red edges lie within classes and blue edges run between classes. Checking the " +
                    "capacities and edge colors of every assignment to these classes " +
                    "excludes an ordinary monochromatic copy in either color. Restricting the coloring gives " +
                    "the lower bound at every smaller positive order.")),
                Paragraph(Text(
                    "The two least positive forcing orders also equal eleven under the certificate label. " +
                    "Restricting any larger host to eleven vertices and including the resulting chain proves " +
                    "target forcing at every order at least eleven for both labels.")),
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
