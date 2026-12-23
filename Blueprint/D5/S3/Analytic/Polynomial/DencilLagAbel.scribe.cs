using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Polynomial;

internal sealed class DencilLagAbelDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/Polynomial/DencilLagAbel.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The decreasing lag weights and their Abel transfer for Dencil's sign polynomial.",
        H("Dencil's lag weights and Abel summation"),
        Blocks(
            Paragraph(Text(
                "Write aₖ = k(k+1)βₖ for the quadratic lag weight, so aₙ = 0. "
                + "Write Sᵢ(x) for the sum of Uⱼ(x)/(j+2) over 0 ≤ j < i.")),
            Theorem("lagWeight_succ_lt", "Strict decrease of the weights",
                "For 1 < α < 2 and 1 ≤ k < n, aₖ₊₁ < aₖ. Positivity and terminating "
                + "coefficient comparisons give the strict inequalities, including the last "
                + "step to the zero terminal weight."),
            Theorem("Q_sub_eval_neg_one_ge_of_partial", "Transfer of a uniform lower bound",
                "For 1 < α < 2 and n ≥ 2, if Sᵢ(x) − Sᵢ(−1) ≥ δ for every 2 ≤ i < n, "
                + "then Q(α,n)(x) − Q(α,n)(−1) ≥ δa₂. Abel summation gives coefficients "
                + "aᵢ − aᵢ₊₁ on the differences. The first partial sum is constant, "
                + "and the remaining coefficients telescope to a₂."),
            Theorem("Q_sub_eval_neg_one_ge_cent_of_partial", "The right-interval margin",
                "Under the same parameter and degree conditions, it suffices to have "
                + "Sᵢ(x) ≥ 71/100 for every 2 ≤ i < n. The alternating sum at −1 is bounded "
                + "above by log 2 < 7/10, yielding the endpoint margin a₂/100.")
        )));

    private static DocumentBlock Theorem(string name, string title, string statement) =>
        Describe.Lean(DescribeId.Create("dencil-lag-abel-" + name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(statement))), DescribeRole.Theorem);
}
