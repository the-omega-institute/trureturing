using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring;

internal sealed class YoshidaNineDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/yoshida2026targetramsey");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The six-edge graph F?B@w has ordinary and target Ramsey numbers nine.",
        H("Ramsey numbers of the graph F?B@w"),
        Blocks(Describe.Lean(
            DescribeId.Create("fbw-exact"),
            DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Coloring/YoshidaNine.fbw_exact"),
            H("Exact forcing orders for F?B@w"),
            StatementSource.FromAuthor(Disp(new Formula.Logic(
                RamseyNumber("R"), FormulaLogicOperator.And, RamseyNumber("TR")))),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text(
                    "Let G be the graph encoded by F?B@w. Normalize the restriction of an " +
                    "arbitrary nine-vertex coloring to its first eight vertices using the " +
                    "checked eight-vertex catalog. The normalization extends by fixing the " +
                    "ninth vertex. A checked chain on the first eight vertices suffices for " +
                    "each of 6,177 catalog entries. At the sole remaining entry, check all " +
                    "256 ways to color the edges incident to the ninth vertex.")),
                Paragraph(Text(
                    "At the exceptional entry the red graph is the complete bipartite graph " +
                    "K₆,₂ encoded by G??F~w. The bipartition of G has sizes three and four, " +
                    "so a red copy would exceed the size of the smaller part. In blue the " +
                    "host is the disjoint union of two cliques. The connected seven-vertex " +
                    "target is too large for either clique. Restricting this avoiding coloring " +
                    "rules out both forcing predicates at every smaller positive order."))),
            DescribeRole.Theorem))));

    private static Formula RamseyNumber(string name) =>
        new Formula.Relation(
            new Formula.FunctionCall(FormulaIdentifier.Create(name), [FormulaDsl.Id("G")]),
            FormulaRelationOperator.Equal,
            D(9));
}
