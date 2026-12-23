using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics.CellularAutomata.Rule110;

internal sealed class PeriodicColumnsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Each bit column evolves independently under Rule 110 on a periodic ring.",
        H("Bit Columns of Periodic Rule 110"),
        Blocks(Describe.Lean(DescribeId.Create("read-periodic-rule-110"),
            DeclarationHandle.Create(
                "D5/S3/StatisticalMechanics/CellularAutomata/Rule110/PeriodicColumns.read_evolve"),
            H("Reading a bit column commutes with any number of updates"),
            StatementSource.FromAuthor(Disp(ColumnFormula())), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "The ring has n plus one cells with indices taken modulo its length. "
                + "The local scalar rule is the disjunction of the center and right bits, "
                + "conjoined with the negation of the conjunction of all three bits. "
                + "The word rule applies the same operations bitwise to the three words.")),
                Paragraph(Text(
                    "The operation repeat is Lean Nat.repeat, applied to a step, a time and a seed, with the resulting row evaluated at a cell. The projection read selects column c at every cell. The formula compares "
                    + "its value at cell j after t word steps with t scalar steps from the "
                    + "projected seed. Induction on t uses the bit identities for disjunction, "
                    + "conjunction and complementation at the three periodic neighbor positions."))),
            DescribeRole.Theorem))));

    private static Formula ColumnFormula()
    {
        Formula n = F.Id("n"), w = F.Id("w"), c = F.Id("c");
        Formula seed = F.Id("S"), time = F.Id("t"), cell = F.Id("j");
        Formula nat = Seq(Mathbb, Grp(F.Id("N")));
        Formula cells = Call("Fin", Seq(n, Plus, D(1)));
        Formula words = new Formula.TypeArrow(cells, Call("BitVec", w));
        Formula left = Call("read", c, Call("repeat", F.Id("wordStep"), time, seed, cell));
        Formula i = F.Id("i");
        Formula projection = Seq(Open, i, Colon, Sp, cells, Sp, Mapsto, Sp,
            Call("read", c, new Formula.Apply(seed, [i])), Close);
        Formula right = Call("repeat", F.Id("scalarStep"), time, projection, cell);
        return All("n", nat, All("w", nat, All("c", Call("Fin", w),
            All("S", words, All("t", nat, All("j", cells,
                new Formula.Relation(left, FormulaRelationOperator.Equal, right)))))));
    }

    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);
}
