using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Factorization;

internal sealed class KarttunenLeastTotientPreimageDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Arith/karttunen2007a129598");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For every natural n greater than one, the least positive gcd-totient preimage exists and is divisible by n times its greatest prime factor.",
        H("Karttunen's Least GCD–Totient Preimage Divisibility"),
        Blocks(Describe.Lean(
            DescribeId.Create("least-gcd-totient-preimage-divisibility"),
            DeclarationHandle.Create("D5/S3/Factorization/KarttunenLeastTotientPreimage.result"),
            H("The greatest prime factor supplies an extra divisor"),
            StatementSource.FromAuthor(ResultFormula()),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text(
                    "OEIS A129598 Conjecture 2 asks whether A129598(n) divides A050399(n) "
                    + "for every n greater than one. On this domain A129598(n) equals n "
                    + "times maxPrimeFac(n), the greatest prime factor of n. A050399(n) "
                    + "is the least positive k with gcd(k, phi(k)) = n, where phi is Euler's "
                    + "totient. IsLeast gives both membership in that positive preimage set "
                    + "and a lower bound on all its elements. The same witness m satisfies "
                    + "the divisibility.")),
                Paragraph(Text(
                    "For existence, take the squarefree radical r of n, write d = gcd(r, phi(r)), "
                    + "and use (n/d)r. Here d divides n and every prime of n/d is already in r. "
                    + "The totient product formula therefore scales the gcd by n/d.")),
                Paragraph(Text(
                    "If a prime q divides the least preimage m but does not divide n, then q "
                    + "cannot divide phi(m). The prime-square totient lemma forces q to occur "
                    + "only once. Write m = qu and d = gcd(u, phi(u)). Removing q from the first "
                    + "gcd argument leaves n = gcd(u, (q - 1)phi(u)). Cancelling d gives "
                    + "n = dt with t = gcd(u/d, q - 1). Since t divides u and 0 < t < q, the "
                    + "positive number tu has gcd-totient value n and is smaller than m. "
                    + "Thus every prime of m divides n.")),
                Paragraph(Text(
                    "Now take r to be the radical of m and p to be the greatest prime factor of n. "
                    + "Since n divides m, p divides r. Every prime q of r is at most p, so p "
                    + "divides none of the factors q - 1 of phi(r). Hence gcd(r, phi(r)) and p "
                    + "are coprime divisors of r. The scaling identity gives "
                    + "n = (m/r) gcd(r, phi(r)), so multiplying their product by m/r "
                    + "proves that n times p divides m."))),
            DescribeRole.Theorem,
            new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("oeis-a129598-karttunen-least-totient-preimage"),
                ResolutionKind.Proved)))));

    private static Formula ResultFormula()
    {
        Formula n = F.Id("n"), m = F.Id("m"), k = F.Id("k");
        Formula naturals = Seq(Mathbb, Grp(F.Id("N")));
        Formula positivePreimages = Seq(
            OpenBrace, k, Sp, InMacro, Sp, naturals, Sp, Mid, Sp,
            new Formula.Logic(
                new Formula.Relation(D(0), FormulaRelationOperator.LessThan, k),
                FormulaLogicOperator.And,
                new Formula.Relation(Call("gcd", k, Call("phi", k)),
                    FormulaRelationOperator.Equal, n)),
            CloseBrace);
        Formula divisibility = new Formula.Relation(
            Seq(n, Sp, Times, Sp, Call("maxPrimeFac", n)), FormulaRelationOperator.Divides, m);
        Formula witness = new Formula.Bind(
            FormulaQuantifier.Exists, FormulaIdentifier.Create("m"), naturals,
            new Formula.Logic(Call("IsLeast", positivePreimages, m),
                FormulaLogicOperator.And, divisibility));
        return Disp(new Formula.Bind(
            FormulaQuantifier.ForAll, FormulaIdentifier.Create("n"), naturals,
            new Formula.Logic(
                new Formula.Relation(D(1), FormulaRelationOperator.LessThan, n),
                FormulaLogicOperator.Implies, witness)));
    }

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(F.Id(name), [.. arguments]);
}
