using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.EdgeColouring.IntervalColoring;

internal sealed class EventCutsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/EventCuts.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/EdgeLabeling/lin2026takagi");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Entry and exit events of the vertex spectra give a cut profile of the same order and span.",
        H("Even event cuts and triangular profiles"),
        Blocks(
            Describe.Lean(DescribeId.Create("intervalcoloring-eventcuts-exists-cut-profile"),
                DeclarationHandle.Create(Prefix + "exists_cut_profile"), H("A cut profile for every interval coloring"),
                StatementSource.FromAuthor(Disp(ExistsCutProfileStatement())), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Rank two events per vertex by time and then by vertex and event kind. Empty spectra have entry and exit times span + 1 and span + 2. Every color prefix includes all events at that time. Its length is even because the active vertices are matching endpoints. Between two even cuts, every changed vertex uses a distinct intervening event. This gives the symmetric-difference bound for the matching capacity inequality. The zero-active cut has no color coordinate."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("intervalcoloring-eventcuts-refined-profile"),
                DeclarationHandle.Create(Prefix + "RefinedCutProfile"), H("Refined widths and windows"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The predicate specifies coordinate bounds, zero-width exclusions, triangular capacities, adjacent width bounds and upper bounds on the number of colors in overlapping windows. The extraction theorem chooses the actual half-cardinalities of the even event cuts."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("intervalcoloring-eventcuts-refined-window"),
                DeclarationHandle.Create(Prefix + "exists_refined_cut_profile"), H("The overlapping-window inequality"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "The entered set at x has cardinality x+b(x) and the exited set at y has cardinality y−b(y). " +
                    "For 1 ≤ x ≤ y < n with y−x < b(x)+b(y), strict overlap yields a vertex in their difference. " +
                    "For each color in the window the vertex has an incident edge. Ordered simple pairs inject these colors into distinct neighbors in the entered set at y minus the exited set at x, excluding the vertex itself. " +
                    "This set of possible neighbors has cardinality y−x+b(x)+b(y)−1 and at most n−1 elements, giving the Lean bound min(n−1, y−x+b(x)+b(y)−1) on the number of colors with coordinates in [x,y]. " +
                    "Lin’s Theorem 11.1 gives min(Δ(G), y−x+b(x)+b(y)−1), where Δ(G) is the maximum degree. The Lean bound is its order-only consequence since Δ(G) ≤ n−1."))), DescribeRole.Theorem))));

    private static Formula ExistsCutProfileStatement() =>
        All("n", V("Nat"), All("s", V("Nat"), All("G", Call("Coloring", V("n"), V("s")),
            Ex("coord", Arrow(Call("Fin", V("s")), V("Nat")), Call("IsCutProfile",
            V("n"), V("coord"))))));

    private static Formula V(string name) => FormulaDsl.Id(name);
    private static Formula App(Formula f, params Formula[] args) => new Formula.Apply(f, [.. args]);
    private static Formula Call(string name, params Formula[] args) => App(new Formula.NamedConstant(FormulaIdentifier.Create(name)), args);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Ex(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Arrow(Formula a, Formula b) => new Formula.TypeArrow(a, b);
}
