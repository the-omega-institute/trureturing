using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen;

internal sealed class YoshidaThirteenTriangleThreeEdgesDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/yoshida2026targetramsey");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The triangle and three disjoint edges have ordinary and target Ramsey numbers thirteen.",
        H("Ramsey numbers of the triangle and three disjoint edges"),
        Blocks(Describe.Lean(
            DescribeId.Create("triangle-three-edges-exact"),
            DeclarationHandle.Create(
                "D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges.census_exact"),
            H("Exact forcing orders"),
            StatementSource.FromAuthor(Disp(new Formula.Logic(
                RamseyNumber("R"), FormulaLogicOperator.And, RamseyNumber("TR")))),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text(
                    "Let G be the disjoint union of a triangle and three edges, with census label " +
                    "``H`?G?CB``. The certificate uses ``H?`@?aG``. Lean checks the vertex permutation " +
                    "between these labels. The ordinary threshold requires a monochromatic copy, and the " +
                    "target threshold requires a Ramsey chain ending in a copy of G.")),
                Paragraph(Text(
                    "On thirteen vertices, the first eight vertices reduce to 6,178 catalog representatives " +
                    "up to relabeling and color exchange. The certificate checks all five successive vertex " +
                    "attachments. Each accepted row specifies six nested monochromatic links with pairwise " +
                    "disjoint edge sets. Earlier witnesses lift along the remaining vertex inclusions.")),
                Paragraph(Text(
                    "On twelve vertices the red graph `K~~~~{??????` is an eight-vertex clique with four " +
                    "isolated vertices. The two-class capacity check excludes an ordinary monochromatic " +
                    "copy of G in either color. Restriction gives ordinary avoidance at every smaller order.")),
                Paragraph(Text(
                    "The checked certificate and census scope are recorded in issue #43919. " +
                    "https://github.com/the-omega-institute/trureturing/issues/43919#issuecomment-7676619585"))),
            DescribeRole.Theorem))));

    private static Formula RamseyNumber(string name) =>
        new Formula.Relation(
            new Formula.FunctionCall(FormulaIdentifier.Create(name), [FormulaDsl.Id("G")]),
            FormulaRelationOperator.Equal,
            D(1, 3));
}
