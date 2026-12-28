using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.EuclideanDivision;

internal sealed class FiveResidueChannelsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Arith/EuclideanDivision/FiveResidueChannels";

    public DocumentDefinition Create()
    {
        Formula a = F.Id("a"), x = F.Id("x"), y = F.Id("y"), i = F.Id("i"), j = F.Id("j");
        Formula zero = D(0), one = D(1), five = D(5), modulus = D(2, 7, 3, 0);
        return DocumentDefinition.Create(ScribeNode.Create(
            "The integers modulo 2730 are the product of the residue rings modulo 2, 3, 5, 7 and 13, with the inverse 1365 a + 910 b + 546 c + 1170 d + 1470 e.",
            H("The integers modulo 2730 in five residues"),
            Blocks(
                Paragraph(Text("The list s consists of the moduli 2, 3, 5, 7 and 13, at the positions 0 to 4. Its product is 2730. The ring residue(m) has the integers as elements and congruence modulo m as equality. The ring channels(s) has families of integers as elements. Its operations act at every position, and two families are equal in it, written equal(a, b), when they are congruent at each of the five positions for the modulus there.")),
                Paragraph(Text("The letters x and y stand for integers and a stands for a family of integers. The map res sends x to the family with the value x at every position. The statement congruent(m, x, y) says that m divides the difference of x and y, and residues(a, x) that x is congruent to a(0), a(1), a(2), a(3) and a(4) modulo 2, 3, 5, 7 and 13. The integers e(0) to e(4) are 1365, 910, 546, 1170 and 1470.")),
                Paragraph(Text("These statements apply the general theorems about pairwise coprime moduli to one list.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("five-channel-ring-isomorphism", "five_channel_ring_isomorphism", "Five residues determine an integer modulo 2730",
                    And(
                        All(Vars(x, y), Same(C("congruent", modulus, x, y), C("equal", C("res", x), C("res", y)))),
                        All(a, Some(x, C("equal", C("res", x), a))),
                        C("equal", C("res", zero), zero), C("equal", C("res", one), one),
                        All(Vars(x, y), And(C("equal", C("res", Plus(x, y)), Plus(C("res", x), C("res", y))),
                            C("equal", C("res", Times(x, y)), Times(C("res", x), C("res", y))),
                            C("equal", C("res", Neg(x)), Neg(C("res", x)))))),
                    "The Lean statement treats 0 and 1 in one clause about constants and the three operations in three separate clauses.",
                    "This is Omega.Arithmetic.FiveChannels.ring_isomorphism."),
                Law("five-residues-combination", "residues_iff_combination", "The integer with five given residues",
                    All(Vars(a, x), Same(C("residues", a, x), C("congruent", modulus, x, Plus(
                        Times(D(1, 3, 6, 5), C("a", zero)), Times(D(9, 1, 0), C("a", one)), Times(D(5, 4, 6), C("a", D(2))),
                        Times(D(1, 1, 7, 0), C("a", D(3))), Times(D(1, 4, 7, 0), C("a", D(4))))))),
                    "The residues may be any integers and need not lie between 0 and the modulus.",
                    "This is Omega.Arithmetic.FiveChannels.residues_iff_combine."),
                Law("five-switches-orthogonal", "five_switches_are_orthogonal_idempotents", "Five orthogonal idempotents modulo 2730",
                    And(
                        All(i, If(Lt(i, five), C("congruent", modulus, Pow(C("e", i), D(2)), C("e", i)))),
                        All(Vars(i, j), If(And(Lt(i, five), Lt(j, five), Ne(i, j)), C("congruent", modulus, Times(C("e", i), C("e", j)), zero))),
                        C("congruent", modulus, Plus(D(1, 3, 6, 5), D(9, 1, 0), D(5, 4, 6), D(1, 1, 7, 0), D(1, 4, 7, 0)), one)),
                    "The letters i and j stand for natural numbers. The sum of the five integers is 5461 = 2 · 2730 + 1.",
                    "This is Omega.Arithmetic.FiveChannels.switches_idempotent."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Rel(Formula left, FormulaRelationOperator relation, Formula right) =>
        new Formula.Relation(left, relation, right);
    private static Formula Ne(Formula left, Formula right) => Rel(left, FormulaRelationOperator.NotEqual, right);
    private static Formula Lt(Formula left, Formula right) => Rel(left, FormulaRelationOperator.LessThan, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Times(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Binary(left, FormulaBinaryOperator.Multiply, right));
    private static Formula Plus(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Binary(left, FormulaBinaryOperator.Add, right));
    private static Formula Neg(Formula body) => new Formula.Negate(body);
    private static Formula Pow(Formula body, Formula exponent) => new Formula.Power(body, exponent);
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Some(Formula variables, Formula body) => Grp(Seq(Open, Exists, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
