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
                "The ring has n plus one cells. The function next advances one cell cyclically, and scalarStep applies the "
                + "scalar Rule 110 update to the source x at the specified cell.")),
                Paragraph(Text(
                    "A zero central output comes either from two zero inputs at its center and right, "
                    + "or from three unit inputs. In the first case the next two outputs cannot be one and zero. "
                    + "In the second case the previous two outputs cannot be zero and one."))),
            DescribeRole.Theorem))));

    private static Formula Statement()
    {
        Formula cells = Call("Fin", Seq(F.Id("n"), Plus, D(1)));
        Formula at = F.Id("i"), source = F.Id("x");
        Formula pattern = Seq(D(0), Comma, Sp, D(1), Comma, Sp, D(0), Comma, Sp, D(1), Comma, Sp, D(0));
        Formula next = Call("next", at);
        Formula third = Call("next", next);
        Formula fourth = Call("next", third);
        Formula values = Seq(Call("scalarStep", source, at), Comma, Sp,
            Call("scalarStep", source, next), Comma, Sp, Call("scalarStep", source, third), Comma, Sp,
            Call("scalarStep", source, fourth), Comma, Sp, Call("scalarStep", source, Call("next", fourth)));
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
