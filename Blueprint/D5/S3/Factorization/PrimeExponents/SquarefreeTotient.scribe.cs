using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Factorization.PrimeExponents;

internal sealed class SquarefreeTotientDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Factorization/PrimeExponents/SquarefreeTotient";

    public DocumentDefinition Create()
    {
        Formula d = F.Id("d");
        Formula k = F.Id("k");
        Formula n = F.Id("n");
        Formula p = F.Id("p");
        Formula s = F.Id("s");
        return DocumentDefinition.Create(ScribeNode.Create(
            "Euler's totient counts coprime residues, and it is the product of p - 1 over the prime divisors exactly for squarefree numbers.",
            H("Euler's totient and squarefree numbers"),
            Blocks(
                Paragraph(Text("All letters stand for natural numbers, except that s is a finite list of natural numbers. A number is squarefree when one is the only number whose square divides it.")),
                Law("totient-counts-coprime-numbers", "totient_counts_coprime_numbers", "The totient counts the smaller coprime numbers",
                    All(
                        n,
                        Some(
                            s,
                            And(
                                Eq(C("totient", n), C("length", s)), C("distinct", s),
                                All(k, Same(C("mem", k, s), And(Lt(k, n), Eq(C("gcd", k, n), D(1)))))))),
                    "The list has every k < n with gcd(k, n) = 1 exactly once. For n = 1 it consists of the number 0.",
                    "This is Omega.Arithmetic.totient_eq_length."),
                Law("squarefree-iff-totient-is-product", "squarefree_iff_totient_is_product", "The totient formula characterizes squarefree numbers",
                    All(
                        d,
                        If(
                            Lt(D(0), d),
                            And(
                                Some(s, And(C("distinct", s), C("primeDivisors", s, d))),
                                All(
                                    s,
                                    If(
                                        And(C("distinct", s), C("primeDivisors", s, d)),
                                        Same(
                                            C("squarefree", d),
                                            Eq(C("totient", d), C("product", p, s, Minus(p, D(1)))))))))),
                    "primeDivisors(s, d) says that the entries of s are exactly the prime divisors of d. Such a list exists, and the equivalence holds for each of them. For d = 1 the list is empty and both sides are true.",
                    "This is Omega.Arithmetic.squarefree_iff_totient_eq_prod with Omega.Arithmetic.distinct_primeDivisors and Omega.Arithmetic.mem_primeDivisors_iff."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Minus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula All(Formula variables, Formula body) =>
        Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Some(Formula variables, Formula body) =>
        Grp(Seq(Open, Exists, Sp, variables, Comma, Sp, body, Close));

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
