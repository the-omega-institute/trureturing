using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability.GraphicalModels;
internal sealed class BinaryPairwiseCycleGapDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "BinaryPairwiseCycleGap", H("Binary pairwise graphical margins and odd-cycle caps"), Blocks(
            Describe.Lean(DescribeId.Create("binary-pairwise-odd-cycle-bound"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleGap.actual_odd_cycle_zero_cell_bound"),
                H("Actual graph odd-cycle zero-cell bound"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For an arbitrary finite simple graph and a closed graph walk with an odd number of marked edges, every nonnegative real binary table has mass-weighted disagreement from the marked edge pattern at least total mass plus the excess mark count times the all-zero cell mass. The proof uses the exact parity identity on walks, and treats real table assignments directly. For a simple cycle this is the odd-cut inequality with its enhanced coefficient, including multiplicities on more general walks."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("binary-pairwise-signed-numerator-even"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleGap.actual_signed_cycle_numerator_even"),
                H("Signed graph-cycle numerator is even"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Integer edge disagreements are literal protected FixedAlphabetMarkov.marginal pushforwards. Their signed sum on any closed simple-graph walk is divisible by two, proved by expansion over the actual full binary assignment table. No nonnegativity assumption is needed for the parity statement."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("binary-pairwise-cycle-divided-bound"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleGap.actual_cycle_divided_upper_bound"),
                H("Actual divided cycle upper bound"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If the real table edge-disagreement marginals coincide with those of a literal integer table, then the marked odd-cycle cut bound is a total-mass minus integer quotient with positive denominator at most the floor of half the walk length minus one. The arithmetic cancellation and the equality of the real cut expression with its integer-marginal expression are established natively."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("binary-pairwise-fractional-cap"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleGap.actual_cycle_cap_fractional_part"),
                H("Exact fractional part of an actual odd-cycle cap"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At integer total mass, every actual odd-cycle cap has integer part n and fractional part r divided by q with integer 0 <= r < q and positive q at most floor((walk length - 1)/2). This native theorem establishes all termwise denominator restrictions; cut-polytope sufficiency and K4-minor-free semigroup normality needed for the global integer-programming gap spectrum are paper-level bridges, not claimed as Lean endpoints here."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("binary-pairwise-pentagon-certificate"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleGap.pentagon_sharp_discrete_certificate"),
                H("Exact pentagon half-gap witness margins"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("On the explicit five-vertex simple graph cycle, the three-row integer table and six-row doubled fractional table have exactly doubled singleton and edge pair marginals, and all-zero counts zero and one respectively. All assertions are proved by kernel reduction; no numerical approximation or native_decide oracle is used."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("binary-pairwise-pentagon-real-cap"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleGap.pentagon_margin_cap"),
                H("Pentagon real cap at one half"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every nonnegative real table of mass three whose actual pentagon edge-disagreement margins equal those of the three-row integer witness has all-zero mass at most one half. The doubled finite witness supplies exact attainment data. The full K4-minor-free gap spectrum uses the additional classical cut-polytope and normality theorems in its written proof; no native lower cactus theorem, general sharp odd-cycle family, or prefix-order theorem is claimed."))),
                DescribeRole.Theorem)
        )));
}
