using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics.CellularAutomata;

internal sealed class PeriodicPredecessorsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A radius-one predecessor on a periodic ring gives a closed walk of overlapping pairs.",
        H("Periodic Predecessors and Closed Labeled Walks"),
        Blocks(Describe.Lean(DescribeId.Create("periodic-predecessor-closed-walk"),
            DeclarationHandle.Create(
                "D5/S3/StatisticalMechanics/CellularAutomata/PeriodicPredecessors.predecessor_iff_labeled_closed_walk"),
            H("Predecessors are equivalent to closed walks with the target labels"),
            StatementSource.FromAuthor(Disp(Statement())), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "Let C be the set of cell indices, with n plus one cells. The successor and predecessor of a cell "
                + "are its next and previous indices modulo the number of cells. The rule f takes the left, center "
                + "and right symbols in that order. The function t assigns the target label to each cell.")),
                Paragraph(Text(
                    "A predecessor x yields the vertex consisting of the previous symbol and the current symbol. "
                    + "The neighboring pairs overlap and the edge label is the target symbol. Conversely, take "
                    + "the second component of each vertex as the source symbol. The overlap at the previous "
                    + "vertex identifies the left symbol and the edge label gives the desired update."))),
            DescribeRole.Theorem))));

    private static Formula Statement()
    {
        Formula alphabet = F.Id("A"), n = F.Id("n");
        Formula cells = Call("Fin", Seq(n, Plus, D(1)));
        Formula i = F.Id("i");
        Formula next = Call("next", i), prev = Call("prev", i), target = Call("t", i);
        Formula pair = Seq(alphabet, Sp, Times, Sp, alphabet);
        Formula here = Call("v", i), there = Call("v", next);
        Formula left = Bind(FormulaQuantifier.Exists, "x", new Formula.TypeArrow(cells, alphabet),
            Bind(FormulaQuantifier.ForAll, "i", cells,
                Eq(Call("f", Call("x", prev), Call("x", i), Call("x", next)), target)));
        Formula right = Bind(FormulaQuantifier.Exists, "v", new Formula.TypeArrow(cells, pair),
            Bind(FormulaQuantifier.ForAll, "i", cells,
                new Formula.Logic(Eq(Call("snd", here), Call("fst", there)), FormulaLogicOperator.And,
                    Eq(Call("f", Call("fst", here), Call("snd", here), Call("snd", there)), target))));
        return Bind(FormulaQuantifier.ForAll, "A", F.Id("Type"),
            Bind(FormulaQuantifier.ForAll, "n", Seq(Mathbb, Grp(F.Id("N"))),
                Bind(FormulaQuantifier.ForAll, "f",
                    new Formula.TypeArrow(alphabet,
                        new Formula.TypeArrow(alphabet, new Formula.TypeArrow(alphabet, alphabet))),
                    Bind(FormulaQuantifier.ForAll, "t",
                        new Formula.TypeArrow(cells, alphabet),
                        new Formula.Logic(Seq(Open, left, Close), FormulaLogicOperator.Iff,
                            Seq(Open, right, Close))))));
    }

    private static Formula Bind(FormulaQuantifier quantifier, string name, Formula domain, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), domain, body);

    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);
}
