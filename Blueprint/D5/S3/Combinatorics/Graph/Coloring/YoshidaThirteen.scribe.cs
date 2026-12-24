using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring;

internal sealed class YoshidaThirteenDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen.";
    private const string StarLabel = "`I?C?G?@w?`";
    private const string PathsLabel = "``I`????H@_``";
    private const string AvoiderLabel = "`K~~~~~~?????`";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/yoshida2026targetramsey");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two ten-vertex six-edge census graphs have ordinary and target Ramsey numbers thirteen.",
        H("Two structural Ramsey thresholds at thirteen"),
        Blocks(
            Entry("relabeling-check", "star_census_checked", "Checked relabeling of the star",
                StatementSource.WithoutFormula(),
                "The vertex map [9, 0, 3, 4, 5, 6, 7, 8, 1, 2] from the star template to the graph " +
                "encoded by " + StarLabel + " passes the graph6 relabeling check. The check verifies " +
                "bijectivity and the adjacency equivalence over all vertex pairs."),
            Lower("star-lower", "star_census_lower", "An avoiding coloring for the star graph", StarLabel),
            Lower("paths-lower", "paths_census_lower", "An avoiding coloring for the two-path graph", PathsLabel),
            Exact("star-exact", "star_census_exact", "Exact thresholds for the star graph", StarLabel,
                "It is a four-vertex star with three disjoint edges."),
            Exact("paths-exact", "paths_census_exact", "Exact thresholds for the two-path graph", PathsLabel,
                "It consists of two three-vertex paths and two disjoint edges."))));

    private static DocumentBlock Lower(string id, string declaration, string title, string label) =>
        Entry(id, declaration, title, StatementSource.WithoutFormula(),
            "The coloring on twelve vertices with red graph " + AvoiderLabel +
            " contains no monochromatic copy of the graph encoded by " + label + ". " +
            "Red is a clique on vertices 0 through 8. All ten target vertices are incident to edges. " +
            "The other three host vertices cover all blue edges, so blue cannot contain the " +
            "four disjoint edges of the target.");

    private static DocumentBlock Exact(string id, string declaration, string title, string label, string shape) =>
        Entry(id, declaration, title,
            StatementSource.FromAuthor(Disp(new Formula.Logic(
                RamseyNumber("R"), FormulaLogicOperator.And, RamseyNumber("TR")))),
            "Let G be the graph encoded by " + label + ". " + shape + " Its ordinary Ramsey number " +
            "is the least positive order forcing a monochromatic copy. Its target Ramsey number is " +
            "the least positive order forcing a Ramsey chain. The terminal copy on thirteen vertices " +
            "extends to a chain through the common five-edge link. Restricting the order-twelve " +
            "avoider to each smaller order rules out ordinary forcing below thirteen.");

    private static DocumentBlock Entry(string id, string declaration, string title,
        StatementSource statement, string proof) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            statement, AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(proof))), DescribeRole.Theorem);

    private static Formula RamseyNumber(string name) =>
        new Formula.Relation(new Formula.FunctionCall(FormulaIdentifier.Create(name), [F.Id("G")]),
            FormulaRelationOperator.Equal, D(1, 3));
}
