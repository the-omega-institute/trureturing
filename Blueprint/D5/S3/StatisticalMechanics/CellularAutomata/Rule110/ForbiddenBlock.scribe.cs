using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics.CellularAutomata.Rule110;

internal sealed class ForbiddenBlockDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The word 01010 is absent from every one-step Rule 110 image on a nonempty ring.",
        H("A Forbidden Block in Rule 110 Images"),
        Blocks(Describe.Lean(DescribeId.Create("rule110-forbidden-block"),
            DeclarationHandle.Create(
                "D5/S3/StatisticalMechanics/CellularAutomata/Rule110/ForbiddenBlock.no_alternating_zero_ended_block"),
            H("Five consecutive cells cannot output 01010"),
            StatementSource.FromAuthor(Disp(Statement())), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "The ring has n plus one cells. The function next advances one cell cyclically, and y is the "
                + "output obtained by applying the scalar Rule 110 update to the source x.")),
                Paragraph(Text(
                    "A zero central output comes either from two zero inputs at its center and right, "
                    + "or from three unit inputs. In the first case the next two outputs cannot be one and zero. "
                    + "In the second case the previous two outputs cannot be zero and one."))),
            DescribeRole.Theorem))));

    private static Formula Statement()
    {
        Formula cells = Call("Fin", Seq(F.Id("n"), Plus, D(1)));
        Formula at = F.Id("i");
        Formula pattern = Seq(D(0), Comma, Sp, D(1), Comma, Sp, D(0), Comma, Sp, D(1), Comma, Sp, D(0));
        Formula values = Seq(Call("y", at), Comma, Sp, Call("y", Call("next", at)), Comma, Sp,
            Call("y", Call("next", Call("next", at))), Comma, Sp,
            Call("y", Call("next", Call("next", Call("next", at)))), Comma, Sp,
            Call("y", Call("next", Call("next", Call("next", Call("next", at))))));
        return Bind("n", Seq(Mathbb, Grp(F.Id("N"))),
            Bind("x", new Formula.TypeArrow(cells, F.Id("Bool")),
                Bind("i", cells,
                    new Formula.Relation(Seq(Open, values, Close), FormulaRelationOperator.NotEqual,
                        Seq(Open, pattern, Close)))));
    }

    private static Formula Bind(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);
}
