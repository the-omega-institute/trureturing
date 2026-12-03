using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.ArithmeticRamsey;

internal sealed class KumthekarGasarchRisingFactorialDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Combinatorics/kumthekar2026rado");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact two-color Rado number of the quadratic rising factorial is twenty-one.",
        H("The quadratic rising-factorial Rado number"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("rising-factorial-rado-number"),
                DeclarationHandle.Create(
                    "D5/S3/Combinatorics/ArithmeticRamsey/KumthekarGasarchRisingFactorial.risingFactorialRadoNumber"),
                H("The least forcing interval"),
                StatementSource.FromAuthor(Statement()),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "The local predicate forced(n) quantifies over Boolean colorings of the natural numbers "
                        + "and uses only their restrictions to the positive interval of length n. Every coloring "
                        + "of that interval extends to the natural numbers. Variables may repeat.")),
                    Paragraph(Text(
                        "On the interval of length twenty, color 1, 2, 5, 6, 15, 16, 19 and 20 red. "
                        + "The red pairs have neither gap two nor gap six, and the blue pairs have no gap twelve. "
                        + "These are the only possible positive gaps in the equation on this interval.")),
                    Paragraph(Text(
                        "On the interval of length twenty-one, an avoiding coloring would give 3 and 17 "
                        + "the color opposite to 1 and give 15 the color of 1, using the triples (3,1,1), "
                        + "(15,3,3) and (17,15,1). The triples (9,3,2) and (15,9,2) force 9 and 2 to differ. "
                        + "If 9 has the color of 1, (11,9,1) forces (17,11,2) to be monochromatic. "
                        + "If 9 has the color of 3, (21,9,3) forces (21,15,2) to be monochromatic.")),
                    Paragraph(Text(
                        "This gives the value at k = 2 and c = 1, the parameter pair excluded in "
                        + "Section 5.6 of Kumthekar and Gasarch."))),
                DescribeRole.Theorem))));

    private static Formula Statement()
    {
        Formula n = F.Id("n"), x = F.Id("x"), y = F.Id("y"), z = F.Id("z");
        Formula nat = Seq(Mathbb, Grp(F.Id("N")));
        Formula coloringType = Seq(nat, Sp, To, Sp, F.Id("Bool"));
        Formula gap = Rel(new Formula.Binary(x, FormulaBinaryOperator.Subtract, y),
            FormulaRelationOperator.Equal,
            new Formula.Binary(z, FormulaBinaryOperator.Multiply,
                Parens(new Formula.Binary(z, FormulaBinaryOperator.Add, D(1)))));
        Formula colors = new Formula.RelationChain(FormulaRelationOperator.Equal,
            [Call("color", x), Call("color", y), Call("color", z)]);
        Formula triple = And(Bounds(x, n), And(Bounds(y, n), And(Bounds(z, n), And(gap, colors))));
        foreach (string variable in new[] { "z", "y", "x" })
            triple = new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(variable), nat, triple);
        Formula definition = new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("color"),
            coloringType, triple);
        Formula smaller = new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("n"), nat,
            new Formula.Logic(Rel(D(0), FormulaRelationOperator.LessThan, n), FormulaLogicOperator.Implies,
                new Formula.Logic(Rel(n, FormulaRelationOperator.LessThan, D(2, 1)),
                    FormulaLogicOperator.Implies, new Formula.Not(Call("forced", n)))));
        return Disp(Seq(Call("forced", n), Equiv, Parens(definition), Quad,
            And(Call("forced", D(2, 1)), Parens(smaller))));
    }

    private static Formula Call(string name, Formula argument) =>
        new Formula.Apply(new Formula.NamedConstant(FormulaIdentifier.Create(name)), [argument]);

    private static Formula Rel(Formula left, FormulaRelationOperator relation, Formula right) =>
        new Formula.Relation(left, relation, right);

    private static Formula Bounds(Formula value, Formula n) =>
        new Formula.RelationChain(FormulaRelationOperator.LessThanOrEqual, [D(1), value, n]);

    private static Formula And(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.And, right);

    private static Formula Parens(Formula formula) => Seq(Open, formula, Close);
}
