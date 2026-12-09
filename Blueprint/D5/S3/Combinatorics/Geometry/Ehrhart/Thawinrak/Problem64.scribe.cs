using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak;

internal sealed class Problem64Document : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Problem64.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/thawinrak2026preorderfilter");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A decorated permutation statistic counts the factorial-scaled magic coefficients of three families of Minkowski sums.",
        H("Decorated permutations and Thawinrak's Problem 6.4"),
        Blocks(
            Describe.Lean(DescribeId.Create("problem64-source-instances"),
                DeclarationHandle.Create(Owner + "problem64_source_instances"),
                H("The magic coefficients in the three families"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Let n be any nonnegative integer. In the principal-filter family, take any reflexive and transitive relation on the n coordinates and sum the trimmed simplices of its principal upper sets, each with weight one. "
                        + "In the preorder-filter family add the trimmed simplex of every nonempty upper set, with an arbitrary nonnegative integral weight for each set. "
                        + "In the cube-augmented family take any finite set of left labels with arbitrary subsets of the n coordinates and arbitrary nonnegative integral weights, then add the closed unit cube. "
                        + "A trimmed simplex is the convex hull of zero and the coordinate unit vectors in its neighborhood.")),
                    Paragraph(Text(
                        "For each of these sums Q there exist rational polynomials E and p with p of degree at most n such that E(t) counts the integer points of the actual scalar dilate tQ for every nonnegative integer t, "
                        + "and E(t) is the sum of p.coeff(i) times t to the power i times (1+t) to the power n-i over i from zero to n. "
                        + "For every pair E and p satisfying those properties, and every nonnegative integer i, n! times p.coeff(i) is the cardinality of the decorated permutations whose statistic equals i.")),
                    Paragraph(Text(
                        "Choose a support H of active principal labels and a bounded Hall-feasible demand vector for the residual neighborhoods outside H, with positive demands on the active principal labels. "
                        + "Partition the n letters into labeled blocks, of size one more than each active principal demand and of size equal to each auxiliary demand, together with the block of unused letters. "
                        + "A global permutation preserves the blocks. In each active principal block the least letter and its partner form a distinguished two-cycle. Each other cycle of length s carries an exponent from zero to s. "
                        + "For every auxiliary cycle of length s choose one of the auxiliary weight's colors and an exponent from one to s. Fixed points are individually indexed cycles of length one. "
                        + "The statistic adds one per active principal block and all chosen exponents. The unused block contributes zero.")),
                    Paragraph(Text(
                        "The lattice-point count is reduced to the capacity inequalities by integer allocations in the summands. The weighted Hall count follows by cloning labels and counting multiset allocations. "
                        + "The squarefree count uses the equivalence between Hall demands and rooted transportation trees, the signed root paths and positive margin flows, and grouping the cloned labels by their original label. "
                        + "The resulting rising and squarefree binomial identities permit polynomial regrouping. The cycle factors count the decorations, and the sum of their monomials extracts the desired statistic fibers. Polynomial uniqueness on natural dilations and injectivity of the magic basis make the interpretation independent of the choice of E and p."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("thawinrak-2026-problem-64"),
                    ResolutionKind.Proved))),
        []));
}
