using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring;

internal sealed class YoshidaSevenDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/yoshida2026targetramsey");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The six-edge graph encoded by E?ro has ordinary and target Ramsey numbers seven.",
        H("Ramsey numbers of the graph E?ro"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("ero-exact"),
                DeclarationHandle.Create(
                    "D5/S3/Combinatorics/Graph/Coloring/YoshidaSeven.ero_exact"),
                H("Exact forcing orders for E?ro"),
                ExactStatement(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Let G be the six-vertex graph encoded by E?ro. A target chain has one " +
                        "monochromatic link of each size from one to six. Successive links embed " +
                        "as ordinary subgraphs. The links have pairwise disjoint host edge sets, " +
                        "and the final link is isomorphic to G.")),
                    Paragraph(Text(
                        "Every coloring on seven vertices is represented in a catalog of 522 " +
                        "colorings up to vertex relabeling and color swap. For each entry, " +
                        "the six links use nested subsets of the edges of G, with a separate " +
                        "injective placement for each link. Checking the placements and colors " +
                        "gives the target chain. Its last link gives the ordinary copy.")),
                    Paragraph(Text(
                        "On six vertices, take a red spanning star and color all other edges " +
                        "blue. The red star contains no two disjoint edges. The blue graph has " +
                        "an isolated vertex, whereas every vertex of G is incident to an edge. " +
                        "The coloring and its restrictions therefore rule out every smaller " +
                        "positive order."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("eno-exact"),
                DeclarationHandle.Create(
                    "D5/S3/Combinatorics/Graph/Coloring/YoshidaSeven.eno_exact"),
                H("Exact forcing orders for E?No"),
                ExactStatement(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Let G be the graph encoded by E?No. Swapping vertices 0 and 2, and 1 and " +
                    "3, sends the E?ro graph to G. This relabeling preserves both forcing " +
                    "predicates at every host order."))),
                DescribeRole.Theorem))));

    private static StatementSource ExactStatement() =>
        StatementSource.FromAuthor(Disp(new Formula.Logic(
            RamseyNumber("R"), FormulaLogicOperator.And, RamseyNumber("TR"))));

    private static Formula RamseyNumber(string name) =>
        new Formula.Relation(
            new Formula.FunctionCall(FormulaIdentifier.Create(name), [FormulaDsl.Id("G")]),
            FormulaRelationOperator.Equal,
            D(7));
}
