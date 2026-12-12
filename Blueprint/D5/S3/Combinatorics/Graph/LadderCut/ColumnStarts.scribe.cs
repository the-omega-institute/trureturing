using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.LadderCut;

internal sealed class ColumnStartsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/LadderCut/ColumnStarts.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Starting columns detect disconnection after arbitrary vertex deletions in the circular or Möbius ladder.",
        H("Starting columns and survivor components"),
        Blocks(
            Describe.Lean(DescribeId.Create("ladder-column-start"), DeclarationHandle.Create(Owner + "ColumnStart"),
                H("Starting columns"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For either seam and n ≥ 2, a start is an occupied column whose preceding boundary has no surviving rail. A boundary is joined when a vertex in one of its columns is adjacent to a vertex in the other and both survive. For n = 2 the two boundary indices refer to the same pair of columns."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("ladder-column-start-components"),
                DeclarationHandle.Create(Owner + "columnStartEquivRowComponent"),
                H("Components at a missing boundary"), StatementSource.FromAuthor(Disp(ComponentEquivalence())),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "Cut at the boundary preceding the chosen origin. The forward map takes a start to its component, using the equivalence from contracting the surviving rungs. The inverse picks the occupied column of least rotated index in the projected component. The origin has no incoming rail by the choice of cut. Elsewhere a surviving incoming rail would give an earlier column in the same component. If a start lay later than the minimum, interval reachability would force a rail into that start."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("ladder-column-start-disconnection"),
                DeclarationHandle.Create(Owner + "row_not_connected_iff_empty_or_two_column_starts"),
                H("Disconnection after deletion"), StatementSource.FromAuthor(Disp(Disconnection())),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "When every boundary retains a rail, all columns are occupied and the survivor graph is connected. Otherwise the starts index the components. The graph fails to be connected exactly when no vertex survives or two distinct starts exist. The support checker's intact successor column guarantees a surviving vertex in its application."))),
                DescribeRole.Theorem))));

    private static Formula ComponentEquivalence()
    {
        var origin = F.Id("o");
        var missing = new Formula.Not(Call("railJoined", F.Id("t"), F.Id("d"), Call("prev", origin)));
        var equivalence = Call("Equiv", Starts(), Call("ConnectedComponent", SurvivorGraph()));
        return LadderParameters(Bind(FormulaQuantifier.ForAll, "o", Call("Fin", F.Id("n")),
            new Formula.Logic(missing, FormulaLogicOperator.Implies, equivalence)));
    }

    private static Formula Disconnection()
    {
        var disconnected = new Formula.Not(Call("Connected", SurvivorGraph()));
        var empty = Call("IsEmpty", Call("RowSurvivor", F.Id("d")));
        var distinct = new Formula.Relation(F.Id("a"), FormulaRelationOperator.NotEqual, F.Id("b"));
        var twoStarts = Bind(FormulaQuantifier.Exists, "a", Starts(),
            Bind(FormulaQuantifier.Exists, "b", Starts(), distinct));
        var alternatives = new Formula.Logic(empty, FormulaLogicOperator.Or, Seq(Open, twoStarts, Close));
        return LadderParameters(new Formula.Logic(disconnected, FormulaLogicOperator.Iff,
            Seq(Open, alternatives, Close)));
    }

    private static Formula LadderParameters(Formula body)
    {
        var n = F.Id("n");
        var size = new Formula.Relation(D(2), FormulaRelationOperator.LessThanOrEqual, n);
        return Bind(FormulaQuantifier.ForAll, "n", F.Id("Nat"),
            new Formula.Logic(size, FormulaLogicOperator.Implies,
                Bind(FormulaQuantifier.ForAll, "t", F.Id("Bool"),
                    Bind(FormulaQuantifier.ForAll, "d", Call("Finset", Call("Vertex", n)), body))));
    }

    private static Formula Starts() => Call("ColumnStart", F.Id("t"), F.Id("d"));
    private static Formula SurvivorGraph() => Call("rowSurvivorGraph", F.Id("t"), F.Id("d"));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula Bind(FormulaQuantifier quantifier, string name, Formula domain, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), domain, body);
}
