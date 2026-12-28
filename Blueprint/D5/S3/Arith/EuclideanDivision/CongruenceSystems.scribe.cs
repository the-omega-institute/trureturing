using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.EuclideanDivision;

internal sealed class CongruenceSystemsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Arith/EuclideanDivision/CongruenceSystems";

    public DocumentDefinition Create()
    {
        Formula s = F.Id("s"), a = F.Id("a"), x = F.Id("x"), y = F.Id("y"), m = F.Id("m"), zero = D(0);
        Formula solved = C("solves", s, a, y), prod = C("prod", s), lcm = C("lcm", s), positive = Lt(zero, lcm);
        return DocumentDefinition.Create(ScribeNode.Create(
            "Finitely many congruences for integers: when they have a solution, which congruence class the solutions form, and the one solution below the least common multiple.",
            H("Systems of finitely many congruences"),
            Blocks(
                Paragraph(Text("The moduli are the entries of a finite list s of natural numbers, and mem(m, s) says that m occurs in s. The product prod(s) and the least common multiple lcm(s) of the empty list are 1. The letter m stands for natural numbers, x and y stand for integers, and congruent(m, y, x) says that m divides the difference of y and x. Congruence modulo zero is equality.")),
                Paragraph(Text("The letter a stands for a family of integers, one for every position of the list. The integer x solves the system, written solves(s, a, x), when for every position i it is congruent to a(i) modulo the entry at i. The family is compatible, written compatible(s, a), when for all positions i and j the integers a(i) and a(j) are congruent modulo the greatest common divisor of the entries at i and j.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("finite-gluing", "finite_gluing", "Finitely many congruences glue to one",
                    All(Vars(s, a), And(
                        If(C("pairwiseCoprime", s), Some(x, All(y, Same(solved, C("congruent", prod, y, x))))),
                        Same(C("compatible", s, a), Some(x, All(y, Same(solved, C("congruent", lcm, y, x))))),
                        Same(All(m, If(C("mem", m, s), Ne(m, zero))), All(x, Some(y, And(Ne(y, x), All(m, If(C("mem", m, s), C("congruent", m, y, x))))))))),
                    "For pairwise coprime moduli every family of residues has a solution, and the solutions are one congruence class modulo the product. In general there is a solution exactly when the residues are compatible, and then the solutions are one congruence class modulo the least common multiple.",
                    "The last clause says that without a zero modulus no integer is determined by its residues. If zero is a modulus, a solution is determined, because congruence modulo zero is equality.",
                    "This is Omega.Arithmetic.NatList.finite_crt_gluing."),
                Law("every-choice-solvable", "every_choice_solvable_iff", "Every choice of residues has a solution only for pairwise coprime moduli",
                    All(s, Same(All(a, Some(x, C("solves", s, a, x))), C("pairwiseCoprime", s))),
                    "For the moduli 2 and 4 the residues 0 and 1 have no solution.",
                    "This is Omega.Arithmetic.NatList.pairwiseCoprime_iff_all_solvable with the two sides exchanged."),
                Law("unique-solution-below-lcm", "unique_solution_below_lcm", "One solution below the least common multiple",
                    All(Vars(s, a), If(And(positive, C("compatible", s, a)),
                        Some(x, And(Le(zero, x), Lt(x, lcm), C("solves", s, a, x), All(y, If(And(Le(zero, y), Lt(y, lcm), solved), Eq(y, x))))))),
                    "The least common multiple is positive exactly when no modulus is zero. In the Lean statement x and y are natural numbers, so the two lower bounds are part of their type.",
                    "This is Omega.Arithmetic.NatList.crt_unique_below_lcm."),
                Law("unique-solution-below-product", "unique_solution_below_product", "One solution below the product",
                    All(Vars(s, a), If(And(C("pairwiseCoprime", s), Lt(zero, prod)),
                        Some(x, And(Le(zero, x), Lt(x, prod), C("solves", s, a, x), All(y, If(And(Le(zero, y), Lt(y, prod), solved), Eq(y, x))))))),
                    "No condition on the residues is needed. The numbers below the product therefore correspond to the families of residues. In the Lean statement x and y are natural numbers.",
                    "This is Omega.Arithmetic.NatList.crt_unique_below_prod."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Rel(Formula left, FormulaRelationOperator relation, Formula right) =>
        new Formula.Relation(left, relation, right);
    private static Formula Eq(Formula left, Formula right) => Rel(left, FormulaRelationOperator.Equal, right);
    private static Formula Ne(Formula left, Formula right) => Rel(left, FormulaRelationOperator.NotEqual, right);
    private static Formula Lt(Formula left, Formula right) => Rel(left, FormulaRelationOperator.LessThan, right);
    private static Formula Le(Formula left, Formula right) => Rel(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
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
