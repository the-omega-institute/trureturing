using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HoffmanLondon;

internal sealed class PathFourDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An independent set specifies exactly the vertices sent to the endpoints.",
        H("Homomorphisms into the four-vertex path"),
        Blocks(
            Describe.Lean(DescribeId.Create("path-four-orientations"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/HoffmanLondon/PathFour.homCount_pathFour"),
                H("Independent sets and orientations"), StatementSource.FromAuthor(Disp(Count())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Fix a bipartition of the connected source. The image of a chosen vertex determines whether the map preserves or reverses the two classes. Within each class there is exactly one endpoint and one interior vertex."))),
                DescribeRole.Theorem)
        )));

    private static Formula Count()
    {
        var v = F.Id("V");
        var g = F.Id("G");
        var s = F.Id("s");
        var independentSets = Seq(OpenBrace, s, Colon, Sp, Call("Set", v), Sp,
            Mid, Sp, Call("IsIndepSet", g, s), CloseBrace);
        var count = new Formula.Relation(Call("homCount", g, Call("pathGraph", D(4))),
            FormulaRelationOperator.Equal,
            new Formula.Binary(D(2), FormulaBinaryOperator.Multiply, Call("card", independentSets)));
        var statement = new Formula.Logic(Call("Connected", g), FormulaLogicOperator.Implies,
            new Formula.Logic(Call("IsBipartite", g), FormulaLogicOperator.Implies, count));
        return new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("V"),
            Seq(F.Id("Type"), Star), Seq(OpenBracket, Call("Finite", v), CloseBracket, Sp,
                new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("G"),
                    Call("SimpleGraph", v), statement)));
    }

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
}
