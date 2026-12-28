using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.EuclideanDivision;

internal sealed class PrimeCharacterizationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Arith/EuclideanDivision/PrimeCharacterization";

    public DocumentDefinition Create()
    {
        Formula a = F.Id("a");
        Formula b = F.Id("b");
        Formula m = F.Id("m");
        Formula p = F.Id("p");
        Formula s = F.Id("s");
        return DocumentDefinition.Create(ScribeNode.Create(
            "Euclid's lemma characterizes the primes above one; a prime divides a list product iff it divides an entry.",
            H("Primes and Euclid's lemma"),
            Blocks(
                Paragraph(Text("All letters stand for natural numbers, except that s is a finite list of natural numbers. A number is prime when it is greater than 1 and its only divisors are 1 and itself. The product prod(s) of the empty list is 1, and mem(m, s) says that m occurs in s.")),
                Paragraph(Text("The module on Euclid's lemma states one direction of the first theorem with a proof that uses the ported library. The proofs here stay inside OmegaMath, to which the mathematics belongs.")),
                Law("prime-iff-divides-a-factor", "prime_iff_dvd_mul", "The primes are the numbers above one that divide a factor of every product they divide",
                    All(p, Same(C("prime", p), And(Lt(D(1), p), All(Vars(a, b), If(C("divides", p, Times(a, b)), Or(C("divides", p, a), C("divides", p, b))))))),
                    "The direction from left to right is Euclid's lemma. Zero and one also have the divisor property; the condition 1 < p excludes them.",
                    "This is Omega.Arithmetic.isPrime_iff_dvd_mul."),
                Law("prime-divides-list-product", "prime_dvd_prod_iff", "A prime divides a product exactly when it divides an entry",
                    All(Vars(p, s), If(C("prime", p), Same(C("divides", p, C("prod", s)), Some(m, And(C("mem", m, s), C("divides", p, m)))))),
                    "The list may be empty and may contain zero.",
                    "This is Omega.Arithmetic.NatList.prime_dvd_prod_iff."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula Or(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Or, right);
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Times(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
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
