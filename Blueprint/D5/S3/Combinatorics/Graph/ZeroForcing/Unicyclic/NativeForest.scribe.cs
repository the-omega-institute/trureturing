using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.ZeroForcing.Unicyclic;

internal sealed class NativeForestDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Deleting the edges of the unique cycle roots each remaining tree at its cycle vertex.",
        H("The forest attached to the cycle"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("native-unique-cycle"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/ZeroForcing/Unicyclic/NativeForest.UniqueCycle"),
                H("Uniqueness of the undirected cycle"),
                StatementSource.FromAuthor(UniqueCycleFormula()),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Certificates/mukherjeeray2026connected")),
                Blocks(
                    Paragraph(Text("A closed walk c in G represents the unique undirected cycle when c is a simple cycle and every simple cycle, based at any vertex, has the same undirected edge set as c. For a walk p, edgeSet(p) is the set of elements of Sym2(V) in its list of traversed edges. The start and direction are free.")),
                    Paragraph(Text("Delete the edges of c from the original graph. The remaining graph is a forest. Connectedness ensures that each vertex reaches a cycle vertex in its residual component. Each edge off the cycle is a bridge, so a tree component cannot join two different cycle vertices. Distances to the cycle roots orient the remaining edges from parents to children."))),
                DescribeRole.Definition))));

    private static Formula UniqueCycleFormula()
    {
        Formula v = F.Id("V"), g = F.Id("G"), a = F.Id("a"), c = F.Id("c");
        Formula w = F.Id("w"), q = F.Id("q");
        Formula sameEdges = new Formula.Relation(
            Call("edgeSet", q), FormulaRelationOperator.Equal, Call("edgeSet", c));
        Formula everyCycle = All("w", v, All("q", Call("Walk", g, w, w),
            new Formula.Logic(Call("IsCycle", q), FormulaLogicOperator.Implies, sameEdges)));
        Formula definition = new Formula.Logic(Call("UniqueCycle", c), FormulaLogicOperator.Iff,
            new Formula.Logic(Call("IsCycle", c), FormulaLogicOperator.And, Seq(Open, everyCycle, Close)));
        return Disp(All("V", Seq(F.Id("Type"), Sp, F.Id("u")), All("G", Call("SimpleGraph", v),
            All("a", v, All("c", Call("Walk", g, a, a), definition)))));
    }

    private static Formula All(string name, Formula type, Formula body) =>
        Seq(Forall, Sp, Open, F.Id(name), Sp, Colon, Sp, type, Close, Comma, Sp, body);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
}
