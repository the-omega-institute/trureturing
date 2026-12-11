using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation;

internal sealed class JedinaJelinekOverlapFibersDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Permutation/JedinaJelinekOverlapFibers.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/jedinajelinek2026avoiding");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Pattern restrictions and finite completion counts for admissible overlaps.",
        H("Common patterns and their completion counts"),
        Blocks(
            Node("prefix-pattern", "Pattern of the first positions", "prefixPattern",
                "Read the values in the first j positions in order and replace each value by its rank within that selection.",
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("admissible-overlaps"),
                DeclarationHandle.Create(Prefix + "admissibleOverlaps"), H("Admissible overlap sizes"),
                StatementSource.FromAuthor(Disp(OverlapFormula())), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Section 1 compares the patterns of the leftmost and bottommost entries. For j ≤ n, " +
                    "prefixPattern reads the first j positions and smallestPattern reads the positions " +
                    "of the j smallest values. Each reads in increasing position order and replaces the " +
                    "selected values by their ranks in Fin(j). Using zero-based positions and ranks " +
                    "preserves the comparisons in both restrictions."))), DescribeRole.Definition),
            Node("admissible-overlap-membership", "Membership in the overlap set", "mem_admissibleOverlaps",
                "A size is in the overlap set exactly when it is at most the permutation size and the two restrictions agree.",
                DescribeRole.Theorem),
            Node("admissible-overlap-pattern-equality", "Equality at a bounded size", "mem_admissibleOverlaps_iff",
                "For a size at most that of the permutation, overlap membership is equivalent to equality of its two patterns.",
                DescribeRole.Theorem),
            Node("full-size-overlap", "The full size is an overlap", "self_mem_admissibleOverlaps",
                "At the full size both restrictions recover the original permutation.",
                DescribeRole.Theorem),
            Node("common-pattern-overlaps", "Overlaps of a common pattern", "admissibleOverlaps_common_pattern",
                "When the first positions and smallest values give the same size-j pattern, it retains exactly the original overlaps of sizes at most j.",
                DescribeRole.Theorem),
            Node("overlap-multiplicity", "Completions at a fixed shared size", "overlapMultiplicity",
                "Fix a common size-j pattern ρ and sizes 0 ≤ m ≤ j ≤ n. When m belongs to the " +
                "admissible overlap set AO(ρ), this weight counts size-n permutations with pattern ρ " +
                "on both the first j positions and the j smallest values, with exactly m entries " +
                "shared by those selections. Choose j − m tail positions and j − m tail values, " +
                "each from a set of size n − j, then permute the unused ranks. When m is outside " +
                "AO(ρ), the completion count is zero and the weight can still be positive. " +
                "For n = 4, j = 3, m = 2 and ρ = 231, the weight is 1 and the count is zero " +
                "because the first two positions of ρ have pattern 12 and its two smallest values " +
                "have pattern 21.",
                DescribeRole.Definition),
            Node("cardinality-by-fibers", "Counting by fibers", "card_eq_sum_card_fibers",
                "The cardinality of a finite domain is the sum of the cardinalities of the fibers over the finite codomain.",
                DescribeRole.Theorem),
            Node("common-pattern-fiber", "Permutations with a fixed common pattern", "CommonPatternFiber",
                "The fiber consists of permutations whose first-position and smallest-value restrictions both have the prescribed pattern.",
                DescribeRole.Definition),
            Node("common-pattern-fiber-cardinality", "Cardinality of a common-pattern fiber", "card_commonPatternFiber",
                "The fiber cardinality is the sum of the completion multiplicities over admissible overlap sizes of its common pattern.",
                DescribeRole.Theorem))));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role);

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

    private static Formula Naturals() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Permutations(Formula n) => Call("Perm", Call("Fin", n));
    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);
    private static Formula Member(Formula element, Formula set) =>
        new Formula.Relation(element, FormulaRelationOperator.MemberOf, set);
    private static Formula AtMost(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
}
