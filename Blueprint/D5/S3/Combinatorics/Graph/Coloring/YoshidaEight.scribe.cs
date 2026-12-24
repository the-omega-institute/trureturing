using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring;

internal sealed class YoshidaEightDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Coloring/YoshidaEight";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/yoshida2026targetramsey");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Three six-edge census graphs have ordinary and target Ramsey numbers eight.",
        H("Three exact order-eight Ramsey pairs"),
        Blocks(
            Paragraph(Text(
                "Every red–blue coloring of the complete graph on eight vertices is represented " +
                "by one of 6,178 catalog entries up to vertex relabeling and color exchange. " +
                "For each target and catalog entry the checker verifies a chain with one " +
                "monochromatic link of each size from one through six. The links have pairwise " +
                "disjoint edge sets and successive links embed as ordinary subgraphs. The final " +
                "link gives the ordinary copy and is transported to the census label by a " +
                "checked graph isomorphism.")),
            Exact("elo", "E?lo", "E?zO",
                "In the seven-vertex coloring FIOxo the red graph is K₃,₃ with an isolated " +
                "vertex. Checking the possible target placements among the three vertex " +
                "parts rules out monochromatic copies of either color."),
            Exact("ehw", "E@hW", "ECr_",
                "In the seven-vertex coloring F?B~o the red graph is K₅,₂. The checker " +
                "rules out monochromatic copies of either color by testing assignments " +
                "of the target vertices to the two parts within their sizes."),
            Exact("ecxo", "ECXo", "ECZ_",
                "The same seven-vertex coloring F?B~o also avoids this target. The " +
                "two-part check uses the edges of ECZ_ for this case."))));

    private static DocumentBlock Exact(string id, string census, string archive, string lower) =>
        Describe.Lean(
            DescribeId.Create(id + "-exact"),
            DeclarationHandle.Create(Module + "." + id + "_exact"),
            H("Exact forcing orders for " + census),
            StatementSource.FromAuthor(Disp(new Formula.Logic(
                RamseyNumber("R"), FormulaLogicOperator.And, RamseyNumber("TR")))),
            AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(
                "Let G be the graph encoded by " + census + ". The chain witnesses use the " +
                "isomorphic labeling " + archive + ". " + lower + " Restriction of the " +
                "avoiding coloring rules out every smaller positive order."))),
            DescribeRole.Theorem);

    private static Formula RamseyNumber(string name) =>
        new Formula.Relation(
            new Formula.FunctionCall(FormulaIdentifier.Create(name), [FormulaDsl.Id("G")]),
            FormulaRelationOperator.Equal,
            D(8));
}
