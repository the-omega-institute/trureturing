using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AdditiveTripleSpectrum;

internal sealed class DifferenceWeightsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/AdditiveTripleSpectrum/DifferenceWeights";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Ordered additive triples are counted by difference weights, whose histogram determines the fixed-cardinality spectrum.",
            "evidence-not-specified-by-formal-manifest",
            Anchor.ParseCanonical("mathlib/module/Mathlib.Algebra.BigOperators.Ring.Finset"),
            Anchor.ParseCanonical("mathlib/module/Mathlib.Algebra.MonoidAlgebra.Defs")),
        H("Ordered differences and the weight histogram"),
        Blocks(
            Node("difference-weight", "differenceWeight", "Ordered difference weight", DescribeRole.Definition,
                "For a finite set B in an additive group, the weight at a counts the ordered pairs (b, b′) in B × B with b′ − b = a."),
            Node("triple-count", "tripleCount", "Ordered additive triple count", DescribeRole.Definition,
                "For finite sets A and B in an additive group, count the ordered triples (a, b, b′) in A × B × B with a + b = b′. If zero belongs to A, every pair (b, b) contributes at that shift."),
            Node("sum-of-weights", "tripleCount_eq_sum_differenceWeight", "Triple count as a sum of weights", DescribeRole.Theorem,
                "For any finite A and B, summing the difference weight of B over the shifts in A gives the triple count. The fibers of the first-coordinate projection are the ordered-pair sets counted by the weights."),
            Node("fiber-card", "fiberCard", "Size of a label fiber", DescribeRole.Definition,
                "For a finite set U and a label function, the fiber size at i is the number of elements of U with label i."),
            Node("subset-fiber-counts", "exists_subset_card_sum_iff_fiberCounts", "Subset selection by label counts", DescribeRole.Theorem,
                "Let I contain every label of U and give each label i a natural-number weight w(i). A subset of U of size s and total weight k exists exactly when natural counts c(i) for i in I are bounded by their fiber sizes, sum to s and have weighted sum k. Labels with equal weights keep separate capacities."),
            Paragraph(Text("For fixed B in a finite additive group, apply subset selection to all shifts. Label each shift by its difference weight and use the label itself as the weight. "
                + "By the triple count identity, a set of s shifts gives k triples exactly when counts from the attained weight classes respect their capacities, sum to s and have weighted sum k. The zero-weight class, when present, is available at its full capacity.")),
            Node("weight-polynomial", "weightPolynomial", "Polynomial for bounded selections", DescribeRole.Definition,
                "For each label i in the finite set I, raise 1 + XY^w(i) to the capacity m(i), then multiply the resulting factors. In the natural-number additive monoid algebra on pairs of naturals, the coefficient index (s, k) records the exponents of X and Y in that order."),
            Node("coefficient-counts-subsets", "weightPolynomial_coeff_eq_card", "Coefficient counts the eligible subsets", DescribeRole.Theorem,
                "When I contains every label of U and the capacities are the label fiber sizes in U, the coefficient at (s, k) counts the subsets of U of size s and total weight k. Each element of U supplies its own choice even when several elements have the same label."),
            Node("positive-coefficient", "weightPolynomial_coeff_pos_iff_fiberCounts", "Positive coefficient and bounded counts", DescribeRole.Theorem,
                "For arbitrary natural weights and capacities on I, the coefficient at (s, k) is positive exactly when the chosen counts are bounded by the capacities, sum to s and have weighted sum k."))));

    private static DocumentBlock Node(string id, string name, string title, DescribeRole role, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
