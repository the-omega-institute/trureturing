using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring;

internal sealed class YoshidaMatchingRobustnessDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Coloring/YoshidaMatchingRobustness.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A monochromatic five-edge matching survives deletions of maximum degree two on fourteen vertices.",
        H("A residual matching bound on fourteen vertices"),
        Blocks(
            Describe.Lean(DescribeId.Create("copy-of-matching"),
                DeclarationHandle.Create(Prefix + "copy_of_matching"),
                H("A subgraph matching realizes a labeled matching"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If a matching subgraph of a finite simple graph has at least k " +
                    "edges, the host contains a copy of the graph of k disjoint edges. Choose k distinct " +
                    "matching edges and label their endpoints. The matching property prevents " +
                    "distinct edges from sharing an endpoint."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("five-matching-after-degree-two"),
                DeclarationHandle.Create(Prefix + "fiveMatching_after_degree_two"),
                H("A five-edge matching in one of the remaining colors"),
                StatementSource.FromAuthor(Disp(MatchingBound())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Suppose the remaining red graph has no five-edge matching. The tight Tutte deletion " +
                    "set has size at most four. Outside it, the number of odd components is at least six " +
                    "plus the deletion size. Any available edge across components is blue. If every component " +
                    "leaves at least seven vertices outside it, the residual blue graph has minimum degree " +
                    "at least five and order at least ten. Applying the tight odd-component count to blue " +
                    "rules out a maximum matching of size at most four. If one component leaves fewer than " +
                    "seven vertices outside it, the odd-component bound gives at least seven vertices in it " +
                    "and at least five outside it. Five outside vertices can then choose distinct blue " +
                    "neighbors in that component."))),
                DescribeRole.Theorem))));

    private static Formula MatchingBound()
    {
        var vertices = Call("Fin", D(1, 4));
        var graphs = Call("SimpleGraph", vertices);
        var red = FormulaDsl.Id("R");
        var deleted = FormulaDsl.Id("D");
        var neighbors = Call("neighborSet", deleted, FormulaDsl.Id("v"));
        var degreeBound = All("v", vertices,
            new Formula.Relation(Call("ncard", neighbors), FormulaRelationOperator.LessThanOrEqual, D(2)));
        var matching = new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("b"),
            FormulaDsl.Id("Bool"), Call("IsContained", Call("matchingGraph", D(5)),
                Call("availableColor", red, deleted, FormulaDsl.Id("b"))));
        return All("R", graphs, All("D", graphs,
            new Formula.Logic(degreeBound, FormulaLogicOperator.Implies, matching)));
    }

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
}
