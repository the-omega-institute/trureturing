using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.Episturmian;

internal sealed class GreedyPalindromicFactorsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Words/Episturmian/GreedyPalindromicFactors.";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/WordFactorizations/jahannia2019palindromic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Greedy palindromic factors", H("Greedy palindromic factors"),
        Blocks(
            Node("palindromic-prefix-iff-centralslice", "palindromic_prefix_iff_centralSlice", "The nonempty palindromic prefixes at a cut are exactly the central slices indexed by its first-child steps. Descent can persist at a singleton in a second child. All sufficiently high steps take the first child, so descent reaches the empty word.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("palindromicprefix", "PalindromicPrefix", "A nonempty palindrome occurring at the cut.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("occursearlier", "OccursEarlier", "The same list occurs at a strictly smaller start. Its occurrence can extend past the cut.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("iszivlempelfactor", "IsZivLempelFactor", "A nonempty palindromic prefix at the cut has no earlier start, and its length is at most the length of every such prefix.", DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("iscrochemorefactor", "IsCrochemoreFactor", "Among nonempty palindromic prefixes with an earlier start, choose one of greatest length. If that set is empty, choose the letter at the cut.", DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("firstfailedsubtraction", "firstFailedSubtraction", "Scan lower directive weights once each from high to low. Stop at the first weight exceeding the current residual and return its level and the residual. Return no pair when every subtraction fits.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("zivlempelstep", "zivLempelStep", "At cut i let k be the first level with weight greater than i. Take the half-open slice of the central word at level k+1 from i to its length minus i. The slice endpoint is the next cut.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("crochemorestep", "crochemoreStep", "At cut i start the lower-weight scan at residual i. At first failure t with residual r, take the central word at level t+1 trimmed by r at both ends. The next cut is i plus the central length minus twice r. If the scan succeeds throughout, take the directive letter at k and advance one.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("zivlempelstep-spec", "zivLempelStep_spec", "The central slice is the shortest new nonempty palindromic prefix and the step advances by its length. Its first start is the cut.", DescribeRole.Theorem, AssessedProvenance.FromRepo(Source)),
            Node("crochemorestep-spec", "crochemoreStep_spec", "The selected prefix satisfies the Crochemore extremum and the step advances by its length. In the failed-subtraction branch the residual is strictly earlier than the cut and is the least start. If the scan finishes, the factor is the actual letter at the cut and the endpoint is one position later.", DescribeRole.Theorem, AssessedProvenance.FromRepo(Source)),
            Node("greedy-steps-at-zero", "greedy_steps_at_zero", "Both factorizations begin with the initial directive letter at zero and advance to one.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("zivlempelfactor-unique", "zivLempelFactor_unique", "Two shortest new palindrome choices at the same cut are equal as words.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("crochemorefactor-unique", "crochemoreFactor_unique", "Two Crochemore choices at the same cut are equal, with the same uniqueness in the singleton fallback.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("factorcuts", "factorCuts", "Begin at zero and iterate the second component of the cut step.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("partitionsword", "PartitionsWord", "Every chosen factor is positive, occurs at its cut and ends at the next cut. Each position belongs to exactly one factor interval. Every finite concatenation recovers the entire prefix through its endpoint.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("greedy-factorizations-of-unbounded-weights", "greedy_factorizations_of_unbounded_weights", "When every cut is exceeded by a directive weight, both local rules hold at every cut. Iterating each rule from zero partitions the whole closure word.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("greedy-factorizations-of-directive-changes", "greedy_factorizations_of_directive_changes", "Arbitrarily late adjacent changes suffice for both greedy rules at every cut and both complete partitions of the closure word.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("greedy-factorizations-of-aperiodic", "greedy_factorizations_of_aperiodic", "For every standard closure word over a finite alphabet with no positive eventual period, the two steps satisfy the palindromic Ziv–Lempel and Crochemore rules at every cut and give two whole-word factorizations. No bound on constant runs or infinite recurrence for every letter is required. The question also asks about nonstandard episturmian words and other families, which remain open here.", DescribeRole.Theorem, AssessedProvenance.FromRepo(Source)))));

    private static DocumentBlock Node(string id, string declaration, string prose,
        DescribeRole role, AssessedProvenance provenance) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration[(declaration.LastIndexOf('.') + 1)..]), H(declaration),
            StatementSource.WithoutFormula(), provenance, Blocks(Paragraph(Text(prose))), role);
}
