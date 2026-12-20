using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability;

internal sealed class LogicalLutWiringDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact evaluation of two six-input NAND circuits under least-significant-first addressing.",
        H("Six-Input Logical LUT Wiring"),
        Blocks(Describe.Lean(DescribeId.Create("logical-lut-init"),
            DeclarationHandle.Create("D5/S0/Computability/LogicalLutWiring.logical_lut_init"),
            H("Both NAND cones give logical INIT 0x82D7D7D77D282828"),
            StatementSource.FromAuthor(Disp(InitFormula())), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("Wires 0 and 1 carry the two constants. Wires 2 through 7 carry "
                + "the six input bitboards, with the first input in the least significant address bit. "
                + "Each gate appends the bitwise NAND of two preceding wires. Both output wires agree "
                + "with the word built independently from the scalar Boolean function. Extracting "
                + "the selected bit agrees with that function at every address. Exactly 32 bits are set."))),
            DescribeRole.Theorem))));

    private static Formula InitFormula()
    {
        Formula init = F.Id("INIT"), address = F.Id("m");
        Formula first = F.Id("firstCone"), second = F.Id("secondCone");
        Formula someInit = Call("some", init);
        Formula read = Call("selectLUT", init, address);
        Formula selects = new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("m"),
            Call("Fin", Num(64)), Equal(read, Call("scalar", address)));
        Formula ones = Equal(Call("setBitCount", init), Num(32));
        return And(Call("topological", first),
            And(Call("topological", second),
            And(Equal(Call("outputAt", first, Num(21)), someInit),
            And(Equal(Call("outputAt", second, Num(25)), someInit),
            And(Equal(Call("table", F.Id("scalar")), init),
            And(selects, ones))))));
    }

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);

    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);
}
