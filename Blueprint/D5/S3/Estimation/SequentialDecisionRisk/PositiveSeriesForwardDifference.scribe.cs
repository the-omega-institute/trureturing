using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Estimation.SequentialDecisionRisk;

internal sealed class PositiveSeriesForwardDifferenceDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Estimation/SequentialDecisionRisk/PositiveSeriesForwardDifference";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A fixed set of output-atom errors controls the negative forward difference of the scaled physical atom.",
        H("Fixed-label obstruction from Poisson atom responses"),
        Blocks(
            Theorem("monomial-difference", "fwdDiff_monomial_at_zero", "Exact monomial differences",
                "The order-q forward difference of the degree-d monomial at zero, with real step h, "
                + "is the product of q!, the second-kind Stirling number S(d,q), and h^d. "
                + "The formula includes order zero, degree zero and step zero."),
            Definition("poisson-normalizer", "poissonNormalizer", "The reference normalizer",
                "Use v ≥ 0 with intensity τ = v^L and endpoint base u = N^(−1/L) v. "
                + "The normalizer is exp(τ) times the square of the sum of u^r for 0 ≤ r < L."),
            Definition("simulated-atom", "augmentedPoissonAtom", "The simulated all-old singleton",
                "For a common Markov kernel, let K(r,s,k) be its conditional probability of sending "
                + "input (r,s,k) to the all-old singleton. Take the expectation of this column "
                + "under the reference law. The same column is used at every label."),
            Theorem("positive-atom-series", "augmentedPoissonAtom_hasSum", "The convergent atom series",
                "Multiplying the simulated atom by the reference normalizer gives a convergent "
                + "sum indexed by (r,s,k). Its monomial degree is r + s + Lk and its coefficient "
                + "is K(r,s,k) times N^(−(r+s)/L)/k!. A probability column makes these coefficients "
                + "nonnegative."),
            Theorem("zero-input-atom", "augmentedPoissonAtom_zero", "The simulated atom at zero intensity",
                "At v = 0, both endpoint lengths and the count are zero. The response is K(0,0,0)."),
            Definition("physical-partition", "physicalPartition", "The physical partition sum",
                "For horizon N and return length L, include triples with r + s + Lk ≤ N. "
                + "The summand is u^(r+s+Lk) times binomial(N−r−s−(L−1)k,k). "
                + "Infeasible triples contribute zero."),
            Theorem("fixed-label-error", "augmentedPoisson_allOld_error_lower_bound", "Finite-label simulation error",
                "Use fixed intensities (j h)^L for j from zero through q, with h ≥ 0. "
                + "Each absolute difference between the simulated and physical atom masses is at "
                + "most the common error ε. In the proof, the simulated atom has nonnegative forward "
                + "difference after multiplication by the reference normalizer, by the monomial "
                + "formula and its convergent series. Apply the same difference to the physical "
                + "atom after multiplying it by the reference normalizer. The positive part of "
                + "the negative difference, divided by the sum of the reference normalizers at the "
                + "nodes weighted by binomial(q,j), is at most ε. This constrains simulation from "
                + "the reference experiment to the physical observation. An eventwise error bound, "
                + "in particular total variation, bounds the singleton errors used here."),
            Paragraph(Text(
                "The one-loop free-endpoint application uses the tiling description in which "
                + "r and s are the lengths of the two private endpoint fragments and k counts "
                + "complete private returns. In that description the binomial coefficient "
                + "counts choices of the complete private tiles after shrinking them to marked "
                + "units. The all-old word has weight one and is the unique maximal-payoff word "
                + "when the private payoff is strictly lower. Thus the input to the theorem is "
                + "the reciprocal partition sum at each label. These identifications use the "
                + "combinatorial parsing of the physical word experiment.")))));

    private static DocumentBlock Definition(string id, string name, string heading, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + name), H(heading),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);

    private static DocumentBlock Theorem(string id, string name, string heading, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + name), H(heading),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
