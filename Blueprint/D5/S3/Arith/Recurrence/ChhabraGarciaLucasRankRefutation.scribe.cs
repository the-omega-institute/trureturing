using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Recurrence;

internal sealed class ChhabraGarciaLucasRankRefutationDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Arith/Recurrence/ChhabraGarciaLucasRankRefutation";
    private const string Digest = "A Lucas sequence with rank five at the prime five has rank exponent one.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Semigroups/chhabragarcia2025matricialdimensiontwo");
    private static readonly LibraryNoteRef PriorValuation =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/murrusanna2018kregularity");

    private static Formula P => Id("P");
    private static Formula Q => Id("Q");
    private static Formula N => Id("n");
    private static Formula Naturals => F.Seq(F.Mathbb, F.Grp(F.Id("N")));
    private static Formula Integers => F.Seq(F.Mathbb, F.Grp(F.Id("Z")));
    private static Formula U(Formula index) => Call("U", P, Q, index);
    private static Formula Rank(Formula prime, Formula index) => Call("HasRank", P, Q, prime, index);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        Digest,
        H("Lucas ranks and their exponents"),
        Blocks(
            Node("U", "The fundamental Lucas sequence", DescribeRole.Definition,
                F.Seq(Equal(U(Num(0)), Num(0)), F.Comma, F.Quad,
                    Equal(U(Num(1)), Num(1)), F.Comma, F.Quad,
                    Equal(U(Add(N, Num(2))), Subtract(
                        Multiply(P, U(Add(N, Num(1)))), Multiply(Q, U(N))))),
                "Equation (2.1) fixes these initial terms and recurrence for arbitrary integer parameters P and Q.",
                AssessedProvenance.FromLiterature(Source)),
            Node("HasRank", "Rank of appearance", DescribeRole.Definition,
                Logic(Rank(Id("p"), N), FormulaLogicOperator.Iff,
                    And(Eligible(N), Bind(FormulaQuantifier.ForAll, "j", Naturals,
                        Logic(Eligible(Id("j")), FormulaLogicOperator.Implies, AtMost(N, Id("j")))))),
                "Section 4 takes the least index at least two with a term divisible by the modulus.",
                AssessedProvenance.FromLiterature(Source)),
            Node("claim", "The universal assertion in Problem 8.5", DescribeRole.Definition,
                Logic(Call("claim"), FormulaLogicOperator.Iff, Claim()),
                "Preprint Problem 8.5, published as journal Problem 24, asks for a finite rank exponent k at every prime p and every positive n and k. The nonzero condition implements the paper's convention that the valuation at zero is infinite.",
                AssessedProvenance.FromLiterature(Source)),
            Node("result", "Failure at prime five and rank five", DescribeRole.Theorem,
                new Formula.Not(Call("claim")),
                "Put S = P² + Q. The recurrence gives U₅ = S² − 5P²S + 5P⁴. Rank five implies 5 divides S and 5 does not divide P. The first two terms vanish modulo 25 and P⁴ is 1 modulo 5, so U₅ is 5 modulo 25. The sequence with P = 1 and Q = −1 attains rank five with fifth term 5.",
                AssessedProvenance.FromRepo(Source, PriorValuation)),
            new DocumentBlock.Section(H("Prior valuation results"), Blocks(
                Paragraph(Text("Murru and Sanna give rank p and valuation one in the nondegenerate case when p ≥ 5, p ∤ Q and p divides the discriminant (Theorem 1.5 and Lemma 2.7).")),
                Paragraph(Text("Carlo Sanna, The p-adic valuation of Lucas sequences (2016), Lemma 3.1, p. 121, gives νₚ(uₚ) = 1 for primes p ≥ 5 with p ∤ b and p ∣ Δ in his setting of coprime a, b and a nondegenerate Lucas sequence. Lemma 2.1(v) gives rank p. With a = P and b = −Q, the discriminant Δ is P² − 4Q, and the Fibonacci parameters satisfy these hypotheses.")),
                Paragraph(Text("Christian Ballot, The p-adic valuation of Lucas sequences when p is a special prime (2019), p. 267, gives rank exponent one for a regular prime p ≥ 5 dividing P² − 4Q. His sequence has Q ≠ 0 and regularity means p ∤ gcd(P,Q). At rank five the recurrence gives 5 ∤ P and 5 ∣ P² − 4Q, so 5 ∤ Q and the rule applies without global coprimality. The universal refutation and the attainable-rank example apply this prior theory. The direct Lean argument proves the exact residue modulo 25."))))),
        anchors: [
            Anchor.ParseCanonical("mathlib/module/Mathlib.Data.Int.ModEq"),
            Anchor.ParseCanonical("mathlib/module/Mathlib.NumberTheory.Padics.PadicVal.Basic"),
            Anchor.ParseCanonical("mathlib/module/Mathlib.Tactic.IntervalCases"),
            Anchor.ParseCanonical("mathlib/module/Mathlib.Tactic.Ring")]));

    private static Formula Eligible(Formula index) =>
        And(AtMost(Num(2), index), new Formula.Relation(Id("p"), FormulaRelationOperator.Divides, U(index)));

    private static Formula Claim()
    {
        var p = Id("p");
        var k = Id("k");
        var input = And(Call("Prime", p), And(AtMost(Num(1), N), AtMost(Num(1), k)));
        var valuation = F.Seq(F.Nu, F.Underscore, F.Grp(F.Id("p")), F.Open, U(N), F.Close);
        var output = And(Rank(p, N), And(NotEqual(U(N), Num(0)), Equal(valuation, k)));
        return Bind(FormulaQuantifier.ForAll, "p", Naturals,
            Bind(FormulaQuantifier.ForAll, "n", Naturals,
                Bind(FormulaQuantifier.ForAll, "k", Naturals,
                    Logic(input, FormulaLogicOperator.Implies,
                        Bind(FormulaQuantifier.Exists, "P", Integers,
                            Bind(FormulaQuantifier.Exists, "Q", Integers, output))))));
    }

    private static Formula AtMost(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);

    private static Formula And(Formula left, Formula right) =>
        Logic(left, FormulaLogicOperator.And, right);

    private static Formula Logic(Formula left, FormulaLogicOperator op, Formula right) =>
        new Formula.Logic(left, op, right);

    private static Formula Bind(FormulaQuantifier quantifier, string name, Formula type, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), type, body);

    private static DocumentBlock Node(string name, string title, DescribeRole role, Formula statement,
        string prose, AssessedProvenance provenance) =>
        Describe.Lean(DescribeId.Create("chhabra-garcia-lucas-" + name.ToLowerInvariant()),
            DeclarationHandle.Create(Gid + "." + name), H(title),
            StatementSource.FromAuthor(F.Disp(statement)), provenance,
            Blocks(Paragraph(Text(prose))), role);
}
