using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.Coding.DecisionTrees;

internal sealed class EquivalentQueriesDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/ConceptDynamics/Coding/DecisionTrees/EquivalentQueries.";

    private static readonly LibraryNoteRef RankingSource =
        LibraryNoteRef.Create("D5/L/Computability/klimoskucera2015experiments");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Adaptive continuation invariance under equivalent Boolean experiments.",
        H("Equivalent Boolean Queries in Adaptive Experiments"),
        Blocks(
            Definition("equivalent-query-branch", "branch", "Answer class",
                "The candidates giving a specified Boolean answer at a query."),
            Definition("equivalent-query-splits", "Splits", "Strict split",
                "A query strictly splits the current finite candidate set if both answer classes are nonempty."),
            Definition("equivalent-query-same", "SameSplit", "Unordered split equality",
                "The two answer classes coincide as finite sets, either with their names preserved or exchanged."),
            Definition("equivalent-query-eligible", "eligible", "Eligible queries",
                "Filter the finite legal pool to the queries that strictly split the current candidate set."),
            Definition("equivalent-query-selector", "Selector", "Deterministic selector",
                "The remaining budget, current candidate set and eligible pool determine either a choice from the pool or a stop."),
            Definition("equivalent-query-leaves", "leaves", "Terminal candidate sets",
                "Stop at budget zero or when the selector returns no query. Otherwise reduce the budget by one, "
                + "erase the chosen query from the legal pool, and concatenate the terminal sets from the two answers."),
            Theorem("equivalent-query-continuation", "leaves_eq_of_eligible_eq", "Continuation from equal eligible pools",
                "With a common Boolean readout and selector, legal pools with equal eligible subsets at the current candidate "
                + "set give identical ordered terminal candidate lists for every continuation budget.",
                "A query that splits a descendant set also splits its ancestor. The two pools therefore agree on eligible "
                + "queries in each child, and deleting the common next query preserves this equality. Induct on the budget."),
            Theorem("equivalent-query-first", "leaves_after_sameSplit", "Swapping equivalent first queries",
                "If two first queries induce the same unordered split at the current candidates, the two concatenated "
                + "terminal candidate lists are permutations for every common continuation budget. Each continuation starts "
                + "from its own answer class and erases its own first query from the same initial pool.",
                "On corresponding children, both first queries are constant. Deleting either gives equal eligible pools. "
                + "The equal-pool theorem then gives identical lists inside corresponding children. A swap of the first "
                + "answers only exchanges the two lists. Mapping a leaf cost and applying List.Perm.sum_eq preserves its "
                + "sum in any additive commutative monoid, including the total weight of mixed terminal sets."),
            Definition("equivalent-query-best", "IsBest", "Least minimizer",
                "An available query is best if its score is minimal and it is least in the fixed linear query order among "
                + "queries with that score."),
            Definition("equivalent-query-representatives", "representatives", "Least representatives",
                "Keep the least available query in each class of unordered split equality on the current candidates."),
            Theorem("equivalent-query-stable", "isBest_iff_representatives", "Stable selection after removing equivalent choices",
                "If a linearly ordered score is constant on classes of unordered split equality in a finite pool, the least "
                + "minimizer over the pool is precisely the least minimizer over its least representatives.",
                "The original least minimizer is the least member of its own class, so it is retained. In the converse "
                + "direction compare any available query with the least member of its class, whose score is equal and whose "
                + "tie order is no later. The result applies to a lexicographic score of worst child impurity and then worst "
                + "child size, since both components depend only on the unordered pair of child sets.",
                AssessedProvenance.FromLiterature(RankingSource)))));

    private static DocumentBlock Definition(string id, string name, string title, string statement) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement))), DescribeRole.Definition);

    private static DocumentBlock Theorem(string id, string name, string title, string statement, string proof,
        AssessedProvenance? source = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), source ?? AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement)), Paragraph(Text(proof))), DescribeRole.Theorem);
}
