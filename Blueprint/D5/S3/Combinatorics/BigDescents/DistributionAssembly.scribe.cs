using static StrataLint.Scribe.DefinitionDsl;
using L = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.BigDescents;

internal sealed class DistributionAssemblyDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/BigDescents/DistributionAssembly.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/elizalderiverazhuang2024bigdescents");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact big-descent frequencies for all length-three bases of size at least three.",
        H("Big descents of classical permutation avoiders"),
        Blocks(
            Paragraph(Text("Write S(n) for the one-line permutations of 1 through n, including the empty word at n = 0. A word avoids a pattern if no subsequence has that relative order. A big descent is an adjacent pair (a, b) with b + 1 < a.")),
            Describe.Lean(
                DescribeId.Create("big-descents-problem-forty-two-distribution"),
                DeclarationHandle.Create(Prefix + "problem42_distribution_set"),
                H("Distribution for every eligible forbidden set"),
                StatementSource.FromAuthor(L.Disp(Distribution())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Pool is the finite catalog of forbidden sets with at least three distinct members of S(3). Sets denotes sets of words, and coe(Q) is the set of members of the finite set Q. Count(P, n, k) is the cardinality of the words in S(n) avoiding every member of P and having exactly k big descents. Coefficient(Q, n, k) is the explicit natural number given by the following four cases, applied in order.")),
                    Paragraph(Text("If 123 and 321 are forbidden, the frequencies vanish above length four. At lengths zero and one there is one word with zero big descents, and at length two there are two. At length three, count the permitted words 132 and 213 at score zero and 231 and 312 at score one. At length four, 2143 contributes at score zero when both 132 and 213 are allowed, and 3412 contributes at score one when both 231 and 312 are allowed.")),
                    Paragraph(Text("If 231 and 312 are forbidden, every avoider has score zero. At score zero, complement the basis by replacing each pattern value v with 4 minus v and sum its skew coefficients for scores zero through n. Value complementation gives a bijection on the underlying avoiders.")),
                    Paragraph(Text("If 132 and 213 are forbidden, use skew sums of increasing consecutive blocks. The number of blocks is at most n, and at most two if 321 is forbidden. A block has size at most two if 123 is forbidden. Each nonfirst block is a singleton if 312 is forbidden, and each nonlast block is a singleton if 231 is forbidden. Consecutive block sizes i and j contribute one to the score exactly when i + j is at least three. For a fixed number of blocks, choose each next positive part within its bound and the remaining total, and subtract its size and new edge score. Sum over choices with enough remaining score. The empty list contributes one precisely when both remainders are zero. Sum these coefficients over the permitted block counts.")),
                    Paragraph(Text("The remaining eight bases contain one pattern from each of the pairs {123, 321}, {132, 213}, and {231, 312}. For n at least two, the frequencies at scores zero and one are two and n minus two. They vanish at higher scores. At lengths zero and one, the unique avoider has score zero. The two mixed-pair families reduce by reverse-complement to a word split at its minimum and a word grown by appending prefix extrema, respectively."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("elizalde-rivera-zhuang-big-descents-problem-4-2"), ResolutionKind.Proved))),
        []));

    private static Formula Distribution()
    {
        var p = Id("P");
        var q = Id("Q");
        var n = Id("n");
        var k = Id("k");
        var nat = L.Seq(L.Mathbb, L.Grp(L.Id("N")));
        var eligible = And(
            new Formula.Relation(p, FormulaRelationOperator.SubsetOf, Call("S", Num(3))),
            new Formula.Relation(Num(3), FormulaRelationOperator.LessThanOrEqual, Call("card", p)));
        var coefficients = Bind(FormulaQuantifier.ForAll, "n", nat,
            Bind(FormulaQuantifier.ForAll, "k", nat,
                Equal(Call("Count", p, n, k), Call("Coefficient", q, n, k))));
        return Bind(FormulaQuantifier.ForAll, "P", Id("Sets"),
            new Formula.Logic(eligible, FormulaLogicOperator.Implies,
                Bind(FormulaQuantifier.Exists, "Q", Id("Pool"),
                    And(Equal(Call("coe", q), p), coefficients))));
    }

    private static Formula Bind(FormulaQuantifier quantifier, string name, Formula domain, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), domain, body);

    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);
}
