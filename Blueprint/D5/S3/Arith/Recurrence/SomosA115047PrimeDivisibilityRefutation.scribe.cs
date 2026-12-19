using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Recurrence;

internal sealed class SomosA115047PrimeDivisibilityRefutationDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Arith/Recurrence/SomosA115047PrimeDivisibilityRefutation";
    private const string Digest =
        "The initial term of OEIS A115047 refutes Somos's prime divisibility conjecture.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/somos2014a115047");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        Digest,
        H("Prime divisibility in OEIS A115047"),
        Blocks(
            Node("a", "The A115047 recurrence", Recurrence(), DescribeRole.Definition,
                AssessedProvenance.FromLiterature(Source),
                "The OEIS entry starts at index 3 with a(3) = 1. The recurrence uses ordinary "
                    + "binomial coefficients and rational division. For n > 3 and 1 <= i <= n - 3, "
                    + "both recursive indices i + 2 and n - i lie between 3 and n - 1. "
                    + "The extension by zero below 3 gives a total function on the natural numbers."),
            Node("claim", "Somos's conjecture", Claim(), DescribeRole.Definition,
                AssessedProvenance.FromLiterature(Source),
                "In the COMMENTS of OEIS A115047, revision 70, Michael Somos writes, "
                    + "\"I conjecture that a(n) is divisible by n if n is a prime.\" "
                    + "The index starts at 3 and the multiplier is an integer. The product is "
                    + "formed in the integers and then embedded in the rationals."),
            Node("result", "The counterexample at index three", new Formula.Not(F.Id("claim")),
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source),
                "The index 3 is prime and a(3) = 1 by the base clause. The conjecture would give "
                    + "1 = 3k for some integer k, but 1 has remainder 1 modulo 3. "
                    + "The same counterexample lies outside the domain of a claim restricted to primes above 3.",
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("somos-a115047-prime-divisibility"), ResolutionKind.Refuted)))));

    private static DocumentBlock Node(string name, string title, Formula formula, DescribeRole role,
        AssessedProvenance provenance, string prose, OpenProblemResolutionClaim? resolution = null) => Describe.Lean(
        DescribeId.Create("somos-a115047-" + name), DeclarationHandle.Create(Gid + "." + name),
        H(title), StatementSource.FromAuthor(Disp(formula)), provenance, Blocks(Paragraph(Text(prose))), role, resolution);

    private static Formula Recurrence()
    {
        var n = F.Id("n");
        var i = F.Id("i");
        var leftIndex = Add(i, D(2));
        var rightIndex = Subtract(n, i);
        var summand = Seq(
            Call("choose", Subtract(n, D(4)), Subtract(i, D(1))), Sp,
            Call("choose", n, Add(i, D(1))), Sp,
            Call("a", leftIndex), Sp, Call("a", rightIndex), Sp,
            i, Sp, Open, Subtract(rightIndex, D(2)), Close);
        var denominator = Seq(D(2), Open, Subtract(n, D(1)), Close);
        var range = Seq(D(1), Sp, Leq, Sp, i, Sp, Leq, Sp, Subtract(n, D(3)));
        var sum = Seq(new Formula.Subscript(Sum, range), Sp, new Formula.Fraction(summand, denominator));
        return Seq(
            Equal(Call("a", D(3)), D(1)), Comma, Quad,
            Bind(FormulaQuantifier.ForAll, "n", NumberSet("N"),
                Implies(Less(n, D(3)), Equal(Call("a", n), D(0)))), Comma, Quad,
            Bind(FormulaQuantifier.ForAll, "n", NumberSet("N"),
                Implies(Less(D(3), n), Equal(Call("a", n), sum))));
    }

    private static Formula Claim()
    {
        var n = F.Id("n");
        var k = F.Id("k");
        var integerProduct = Seq(Cast(n, NumberSet("Z")), Sp, Cdot, Sp, k);
        var witness = Bind(FormulaQuantifier.Exists, "k", NumberSet("Z"),
            Equal(Call("a", n), Cast(integerProduct, NumberSet("Q"))));
        var universal = Bind(FormulaQuantifier.ForAll, "n", NumberSet("N"),
            Implies(AtMost(D(3), n), Implies(Call("Prime", n), witness)));
        return new Formula.Logic(F.Id("claim"), FormulaLogicOperator.Iff, Seq(Open, universal, Close));
    }

    private static Formula NumberSet(string name) => Seq(Mathbb, Grp(F.Id(name)));

    private static Formula Cast(Formula value, Formula type) => Seq(Open, value, Colon, Sp, type, Close);

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);

    private static Formula Bind(FormulaQuantifier quantifier, string name, Formula type, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), type, body);

    private static Formula Implies(Formula premise, Formula conclusion) =>
        new Formula.Logic(premise, FormulaLogicOperator.Implies, conclusion);

    private static Formula AtMost(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);

    private static Formula Less(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
}
