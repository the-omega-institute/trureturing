using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring;

internal sealed class YoshidaMatchingRobustnessDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Coloring/YoshidaMatchingRobustness.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A monochromatic five-edge matching survives deletions of maximum degree two on fourteen vertices.",
        H("A residual matching bound on fourteen vertices"),
        Blocks(Describe.Lean(DescribeId.Create("five-matching-after-degree-two"),
            DeclarationHandle.Create(Prefix + "fiveMatching_after_degree_two"),
            H("A five-edge matching in one of the remaining colors"),
            StatementSource.FromAuthor(Disp(new Formula.Logic(
                new Formula.Relation(Call("maxDegree", FormulaDsl.Id("D")), FormulaRelationOperator.LessThanOrEqual, D(2)),
                FormulaLogicOperator.Implies,
                new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("b"), FormulaDsl.Id("Bool"),
                    Call("IsContained", Call("matchingGraph", D(5)), Call("availableColor", FormulaDsl.Id("R"), FormulaDsl.Id("D"), FormulaDsl.Id("b"))))))),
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

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
}
