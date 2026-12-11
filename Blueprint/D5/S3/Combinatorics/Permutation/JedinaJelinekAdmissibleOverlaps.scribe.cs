using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation;

internal sealed class JedinaJelinekAdmissibleOverlapsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Permutation/JedinaJelinekAdmissibleOverlaps.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/jedinajelinek2026avoiding");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite recurrence and a limit for prescribed admissible-overlap sets.",
        H("Admissible-overlap probabilities of permutations"),
        Blocks(
            Describe.Lean(DescribeId.Create("admissible-overlaps"),
                DeclarationHandle.Create(Prefix + "admissibleOverlaps"), H("Admissible overlap sizes"),
                StatementSource.FromAuthor(Disp(OverlapFormula())), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Section 1 compares the patterns of the leftmost and bottommost entries. For j ≤ n, " +
                    "prefixPattern reads the first j positions and smallestPattern reads the positions " +
                    "of the j smallest values. Each reads in increasing position order and replaces the " +
                    "selected values by their ranks in Fin(j). Using zero-based positions and ranks " +
                    "preserves the comparisons in both restrictions."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("overlap-weight"),
                DeclarationHandle.Create(Prefix + "overlapWeight"), H("Completion weight for a common pattern"),
                StatementSource.FromAuthor(Disp(WeightFormula())), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "The definition uses natural subtraction for all its arguments. In the counting range " +
                    "where every size in X is at most j and j ≤ n, m counts the entries shared by the " +
                    "prefix and smallest-values subsequence. If their common pattern has overlap set " +
                    "X ∪ {j}, its restrictions agree on those entries exactly for m in X ∪ {j}. " +
                    "For each such m there are two choices of j − m elements from a tail of size n − j. " +
                    "One chooses the larger values in the prefix and the other chooses the positions " +
                    "after the prefix for the remaining small values. The common pattern fixes all " +
                    "placements on the two restrictions. The factorial counts the arbitrary bijections " +
                    "between unused positions and values. The binomial coefficient vanishes when " +
                    "j − m exceeds n − j."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("overlap-count"),
                DeclarationHandle.Create(Prefix + "overlapCount"), H("Exact overlap-set count"),
                StatementSource.FromAuthor(Disp(CountFormula())), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "The count includes exactly the permutations of Fin(n) whose overlap set equals " +
                    "X ∪ {n}. Dividing by n! gives the corresponding probability under the uniform " +
                    "distribution on all permutations of Fin(n)."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("admissible-overlap-probabilities"),
                DeclarationHandle.Create(Prefix + "result"), H("Finite recurrence and limiting probability"),
                StatementSource.FromAuthor(Disp(ResultFormula())), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Section 5 asks for the probability of exactly the overlap set {0, 1, n} " +
                        "and its limit, then for the limit with {0, 1} replaced by any fixed finite " +
                        "set X containing 0 and 1. Write a(X,n) for overlapCount X n and B(X,n,j) " +
                        "for overlapWeight X n j. At n = max X the recurrence has an empty sum and " +
                        "weight one. The value a(X,max X) counts overlap set X at that size.")),
                    Paragraph(Text(
                        "At larger sizes, count permutations with overlap set X through max X. " +
                        "Partition by the first larger overlap j, which exists because n is an overlap. " +
                        "The common size-j pattern inherits exactly the overlaps through j, so its " +
                        "overlap set is X ∪ {j}. Each such pattern contributes B(X,n,j) completions. " +
                        "At j = n the weight is one and the contribution is a(X,n).")),
                    Paragraph(Text(
                        "After division by n!, the shared size has a hypergeometric distribution from " +
                        "intersecting a fixed prefix of size j with the uniform positions of the j " +
                        "smallest values. Each normalized multiplicity is its mass at m times m! " +
                        "divided by (j!)². The first moment j²/n concentrates the mass at zero for " +
                        "each fixed j. Since 0 belongs to X, the contribution from m in X tends to " +
                        "a(X,j)/(j!)² and is bounded by the summable sequence (max X)!/j!. The sum of " +
                        "the additional m = j terms for max X < j < n is at most 3/n for n ≥ 1. " +
                        "The real limit takes n through the naturals and sums over j > max X, " +
                        "with zero terms at all other natural indices."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("jedina-jelinek-2026-admissible-overlap-probabilities"),
                    ResolutionKind.Proved)))));

    private static Formula OverlapFormula()
    {
        Formula n = F.Id("n");
        Formula permutation = F.Id("A");
        Formula j = F.Id("j");
        Formula samePattern = Equal(Call("prefixPattern", permutation, j),
            Call("smallestPattern", permutation, j));
        Formula characterization = new Formula.Logic(
            Member(j, Call("admissibleOverlaps", permutation)), FormulaLogicOperator.Iff,
            Parenthesized(new Formula.Logic(AtMost(j, n), FormulaLogicOperator.And, samePattern)));
        return All("n", Naturals(), All("A", Permutations(n), All("j", Naturals(), characterization)));
    }

    private static Formula WeightFormula()
    {
        Formula x = F.Id("X");
        Formula n = F.Id("n");
        Formula j = F.Id("j");
        Formula m = F.Id("m");
        Formula tail = Subtract(n, j);
        Formula difference = Subtract(j, m);
        Formula choices = new Formula.Power(Call("choose", tail, difference), D(2));
        Formula completions = Multiply(choices, Factorial(Parenthesized(Subtract(tail, difference))));
        Formula weight = SumOver(Member(m, Insert(j, x)), completions);
        return All("X", Call("Finset", Naturals()), All("n", Naturals(), All("j", Naturals(),
            Equal(Call("overlapWeight", x, n, j), weight))));
    }

    private static Formula CountFormula()
    {
        Formula x = F.Id("X");
        Formula n = F.Id("n");
        Formula permutation = F.Id("A");
        Formula permutations = Seq(OpenBrace, Sp, Member(permutation, Permutations(n)), Sp, Mid, Sp,
            Equal(Call("admissibleOverlaps", permutation), Insert(n, x)), Sp, CloseBrace);
        return All("X", Call("Finset", Naturals()), All("n", Naturals(),
            Equal(Call("overlapCount", x, n), new Formula.Absolute(permutations))));
    }

    private static Formula ResultFormula()
    {
        Formula x = F.Id("X");
        Formula n = F.Id("n");
        Formula j = F.Id("j");
        Formula maximum = Seq(Max, Open, x, Close);
        Formula count = Call("a", x, n);
        Formula countAtMaximum = Call("a", x, maximum);
        Formula later = Seq(maximum, Sp, Lt, Sp, j, Sp, Lt, Sp, n);
        Formula finiteSum = SumOver(later, Multiply(Call("a", x, j), Call("B", x, n, j)));
        Formula recurrence = All("n", Naturals(),
            new Formula.Logic(AtMost(maximum, n), FormulaLogicOperator.Implies,
                Equal(new Formula.Binary(count, FormulaBinaryOperator.Add, finiteSum),
                    Multiply(countAtMaximum, Call("B", x, n, maximum)))));
        Formula probability = new Formula.Fraction(count, Factorial(n));
        Formula normalizedAnchor = new Formula.Fraction(countAtMaximum,
            new Formula.Power(Parenthesized(Factorial(maximum)), D(2)));
        Formula normalizedTerm = new Formula.Fraction(Call("a", x, j),
            new Formula.Power(Parenthesized(Factorial(j)), D(2)));
        Formula tail = SumOver(Seq(maximum, Sp, Lt, Sp, j), normalizedTerm);
        Formula limit = Equal(Seq(new Formula.Subscript(Lim, Seq(n, Sp, To, Sp, Infty)), Sp, probability),
            Subtract(normalizedAnchor, tail));
        Formula hypotheses = new Formula.Logic(Member(D(0), x), FormulaLogicOperator.And, Member(D(1), x));
        Formula conclusion = new Formula.Logic(Parenthesized(recurrence), FormulaLogicOperator.And,
            Parenthesized(limit));
        return All("X", Call("Finset", Naturals()), new Formula.Logic(
            Parenthesized(hypotheses), FormulaLogicOperator.Implies, Parenthesized(conclusion)));
    }

    private static Formula Naturals() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Permutations(Formula n) => Call("Perm", Call("Fin", n));
    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);
    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Member(Formula element, Formula set) =>
        new Formula.Relation(element, FormulaRelationOperator.MemberOf, set);
    private static Formula AtMost(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Insert(Formula element, Formula set) =>
        Seq(set, Sp, Cup, Sp, new Formula.SetLiteral([element]));
    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula Factorial(Formula value) => Seq(value, Bang);
    private static Formula SumOver(Formula index, Formula term) => Seq(new Formula.Subscript(Sum, index), Sp, term);
    private static Formula Multiply(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Subtract(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
}
