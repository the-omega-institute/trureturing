using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ArithSums;

internal sealed class ZhangCharacterSumDifferenceInfinitudeDocument : IScribeDocumentDefinition
{
    private const string Slug = "zhang-character-sum-difference-question-b";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ArithSums/zhang2025problems");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Infinitely many ordered pairs of integer polynomials have Legendre character-sum difference one at every odd prime.",
        H("Zhang's Question (B) on polynomial character sums"),
        Blocks(Describe.Lean(
            DescribeId.Create(Slug + "-result"),
            DeclarationHandle.Create("D5/S3/ArithSums/ZhangCharacterSumDifferenceInfinitude.result"),
            H("An infinite family with a common difference of one"),
            StatementSource.FromAuthor(Disp(ResultFormula())),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text(
                    "Zhang's Question (B), equation (2) on printed page 3, asks for infinitely many pairs "
                        + "of fundamentally different integer-coefficient polynomials with a fixed difference between "
                        + "their Legendre character sums. The preceding corollary supplies the odd-prime quantifier. "
                        + "The same integer c works for every pair in the set and every odd prime.")),
                Paragraph(Text(
                    "The pair u has first and second components fst(u) and snd(u). The frozen characterSum "
                        + "uses the integers 1 through p−1. FundamentallyDifferent requires unequal Legendre "
                        + "symbols at some input in that interval for each odd prime p. The prime proof supplies "
                        + "the instance used by both definitions.")),
                Paragraph(Text(
                    "For each natural r use X² and (X−2ʳ)². At an odd prime p the shift 2ʳ is nonzero modulo p. "
                        + "The first symbol is one throughout the interval. The second is zero at the unique "
                        + "representative of 2ʳ and one at every other input. That representative witnesses "
                        + "fundamental difference and contributes the entire sum difference. If the pairs for r "
                        + "and s are equal, evaluating the second polynomials at 2ʳ gives (2ʳ−2ˢ)²=0. "
                        + "Strict increase of powers of two gives r=s, so the pairs form an infinite set."))),
            DescribeRole.Theorem,
            new OpenProblemResolutionClaim(ProblemSlugRef.Create(Slug), ResolutionKind.Proved)))));

    private static Formula ResultFormula()
    {
        var c = F.Id("c");
        var p = F.Id("p");
        var u = F.Id("u");
        var f = Call("fst", u);
        var g = Call("snd", u);
        var polynomials = Seq(new Formula.Integers(), OpenBracket, F.Id("X"), CloseBracket);
        var oddPrime = new Formula.Logic(Call("Prime", p), FormulaLogicOperator.And,
            new Formula.Relation(p, FormulaRelationOperator.NotEqual, D(2)));
        var difference = new Formula.Binary(Call("characterSum", p, f),
            FormulaBinaryOperator.Subtract, Call("characterSum", p, g));
        var perPrime = new Formula.Logic(Call("FundamentallyDifferent", p, f, g), FormulaLogicOperator.And,
            new Formula.Relation(difference, FormulaRelationOperator.Equal, c));
        var allOddPrimes = new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("p"),
            Seq(Mathbb, Grp(F.Id("N"))), new Formula.Logic(oddPrime, FormulaLogicOperator.Implies, perPrime));
        var pairs = Seq(OpenBrace, u, Sp, InMacro, Sp, polynomials, Sp, Times, Sp, polynomials, Sp, Mid, Sp,
            allOddPrimes, CloseBrace);
        return new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("c"), new Formula.Integers(),
            new Formula.Logic(new Formula.Relation(c, FormulaRelationOperator.Equal, D(1)),
                FormulaLogicOperator.And, Call("Infinite", pairs)));
    }

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
}
