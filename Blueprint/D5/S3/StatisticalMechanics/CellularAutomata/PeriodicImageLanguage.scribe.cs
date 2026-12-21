using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics.CellularAutomata;

internal sealed class PeriodicImageLanguageDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A radius-one rule compares its periodic images with its finite output words on the integer line.",
        H("Periodic Images and Line Words"),
        Blocks(Describe.Lean(DescribeId.Create("periodic-line-image-counts"),
            DeclarationHandle.Create(
                "D5/S3/StatisticalMechanics/CellularAutomata/PeriodicImageLanguage.ring_line_image_card_bounds"),
            H("The line word count lies between two periodic image counts"),
            StatementSource.FromAuthor(Disp(Statement())), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "Fix a finite alphabet and a radius-one update that reads the left, center and right symbols. "
                + "The function a counts distinct outputs on the ring of the indicated length. "
                + "The function b counts distinct output words at that length on the integer line.")),
                Paragraph(Text(
                    "Repeat a ring input periodically on the line to realize the whole ring output as one word. "
                    + "Conversely, take the input window for a line word together with both exterior neighbors. "
                    + "On the resulting ring, deleting the two boundary output cells recovers the word. "
                    + "These maps give the lower and upper cardinality bounds."))),
            DescribeRole.Theorem))));

    private static Formula Statement()
    {
        Formula n = F.Id("n");
        Formula ring = Call("a", Seq(n, Plus, D(1)));
        Formula line = Call("b", Seq(n, Plus, D(1)));
        Formula largerRing = Call("a", Seq(n, Plus, D(3)));
        return new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("n"),
            Seq(Mathbb, Grp(F.Id("N"))),
            new Formula.Logic(
                new Formula.Relation(ring, FormulaRelationOperator.LessThanOrEqual, line),
                FormulaLogicOperator.And,
                new Formula.Relation(line, FormulaRelationOperator.LessThanOrEqual, largerRing)));
    }

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(F.Id(name), [.. arguments]);
}
