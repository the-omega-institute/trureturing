using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring.YoshidaTen.Census.SevenVertices;

internal sealed class YoshidaTenTarget32Document : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/yoshida2026targetramsey");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The six-edge census graph F@MAG has ordinary and target Ramsey numbers ten.",
        H("Ramsey numbers of the graph F@MAG"),
        Blocks(Describe.Lean(
            DescribeId.Create("target32-exact"),
            DeclarationHandle.Create(
                "D5/S3/Combinatorics/Graph/Coloring/YoshidaTen/Census/SevenVertices/Target32.exact"),
            H("Exact forcing orders for F@MAG"),
            StatementSource.FromAuthor(Disp(new Formula.Logic(
                RamseyNumber("R"), FormulaLogicOperator.And, RamseyNumber("TR")))),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text(
                    "Let G be the graph encoded by F@MAG. The certificate uses the labeling FCQaO. A " +
                    "checked vertex permutation matches all adjacencies and transfers both forcing " +
                    "predicates to G.")),
                Paragraph(Text(
                    "Normalize the first eight vertices of an arbitrary ten-vertex coloring using " +
                    "the 6,178 representatives up to vertex relabeling and color exchange. Extend " +
                    "the normalization by one vertex at a time. The replay expands 15 order-eight " +
                    "roots and 10 order-nine prefixes, testing 256 or 512 incident masks per " +
                    "expansion, respectively. It checks 623, 32, and 7 distinct chain patterns at " +
                    "orders eight, nine, and ten. Every assignment ending in a chain checks its fit " +
                    "to the corresponding host. An earlier chain lifts through each vertex " +
                    "inclusion.")),
                Paragraph(Text(
                    "The nine-vertex coloring with red graph H??F~z} avoids G in both colors. The " +
                    "backtracking check exhausts injective placements in both colors. Restricting " +
                    "this coloring rules out both forcing predicates at every smaller positive " +
                    "order.")),
                Paragraph(Text(
                    "Certificate source " +
                    "https://github.com/the-omega-institute/trureturing/issues/43919#issuecomment-7674672798"))),
            DescribeRole.Theorem))));

    private static Formula RamseyNumber(string name) =>
        new Formula.Relation(
            new Formula.FunctionCall(FormulaIdentifier.Create(name), [FormulaDsl.Id("G")]),
            FormulaRelationOperator.Equal,
            D(1, 0));
}
