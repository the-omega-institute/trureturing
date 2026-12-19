using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Census;

internal sealed class YoshidaNineTarget28Document : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/yoshida2026targetramsey");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The six-edge census graph FCO_w has ordinary and target Ramsey numbers nine.",
        H("Ramsey numbers of the graph FCO_w"),
        Blocks(Describe.Lean(
            DescribeId.Create("target28-exact"),
            DeclarationHandle.Create(
                "D5/S3/Combinatorics/Graph/Coloring/YoshidaNine/Census/Target28.exact"),
            H("Exact forcing orders for FCO_w"),
            StatementSource.FromAuthor(Disp(new Formula.Logic(
                RamseyNumber("R"), FormulaLogicOperator.And, RamseyNumber("TR")))),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text(
                    "Let G be the graph encoded by FCO_w. The witnesses use the isomorphic " +
                    "labeling FCOf?. A checked vertex permutation matches all adjacencies " +
                    "and transfers both forcing predicates to G.")),
                Paragraph(Text(
                    "Normalize the first eight vertices of an arbitrary nine-vertex coloring " +
                    "using the 6,178 representatives up to vertex relabeling and color " +
                    "exchange. Lift this normalization by fixing the ninth vertex. At 6,174 " +
                    "roots the assignment selects from 943 checked chains on eight vertices. " +
                    "At the other 4 roots, check all 256 colorings of the incident edges " +
                    "per root. The 1,024 assignments there select from 5 checked chains on " +
                    "nine vertices.")),
                Paragraph(Text(
                    "The eight-vertex coloring with red graph G??F~w avoids G in both colors. " +
                    "The backtracking check exhausts injective placements in each color. " +
                    "Restricting the avoider rules out both forcing predicates at every smaller " +
                    "positive order.")),
                Paragraph(Text(
                    "Certificate source https://github.com/the-omega-institute/trureturing/" +
                    "issues/43919#issuecomment-7673430300"))),
            DescribeRole.Theorem))));

    private static Formula RamseyNumber(string name) =>
        new Formula.Relation(
            new Formula.FunctionCall(FormulaIdentifier.Create(name), [FormulaDsl.Id("G")]),
            FormulaRelationOperator.Equal,
            D(9));
}
