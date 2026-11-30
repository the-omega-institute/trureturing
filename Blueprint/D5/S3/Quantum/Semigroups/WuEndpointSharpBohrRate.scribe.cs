using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Semigroups;

internal sealed class WuEndpointSharpBohrRateDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Semigroups/WuEndpointSharpBohrRate.";
    private static readonly LibraryNoteRef Wu = LibraryNoteRef.Create("D5/L/SpinModels/wu2026sharp");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The optimal linear-degree margin for the scalar Wu Bohr coefficients.",
        H("Sharp finite-exponent Bohr margin"), Blocks(
            Entry("bohr-factor", "B", "Bohr factor",
                "At exponent r, the factor at nonzero frequency v is "
                + "sinh((1−1/r)v/2) divided by sinh(v/(2r)). At zero it is r−1.",
                DescribeRole.Definition),
            Entry("endpoint-log-ratio", "G", "Log ratio and endpoint time",
                "G(p,q,v) is the logarithm of B(q,v)/B(p,v). At cap β, the proposed endpoint "
                + "time is G(p,q,β)/2 in the normalization of the physical degree semigroup.",
                DescribeRole.Definition),
            Entry("margin", "K", "Linear-degree margin",
                "K(p,q,v) is G(p,q,v) minus (1/p−1/q)v.",
                DescribeRole.Definition),
            Entry("endpoint-bound", "endpoint_bound", "Finite-degree bound",
                "For real 1 < p < q, β ≥ 0, ℓ ≥ 2 and absolute frequency 0 ≤ v ≤ ℓβ, "
                + "G(p,q,v) ≤ ℓG(p,q,β)−(ℓ−1)K(p,q,β). The log ratio increases "
                + "and its positive correction K decreases with nonnegative frequency.",
                DescribeRole.Theorem),
            Entry("quadratic-bound", "endpoint_quadratic_bound", "Damped quadratic coefficient",
                "Under the hypotheses of the finite-degree bound, half of "
                + "B(p,v)−exp(−ℓG(p,q,β))B(q,v) is at least half of "
                + "B(p,v)(1−exp(−(ℓ−1)K(p,q,β))). This is the scalar coefficient per "
                + "squared KMS norm of a centered Hermitian Wick component in the undivided deficit. In the companion "
                + "theory §25 the divided deficit has this coefficient divided by q−p. "
                + "At zero cap the displayed inequality is an equality at v = 0.",
                DescribeRole.Theorem),
            Entry("cap-limit", "margin_tendsto_at_cap", "Large degrees at the cap frequency",
                "For real 1 < p < q and β ≥ 0, the quotient "
                + "(ℓG(p,q,β)−G(p,q,ℓβ))/(ℓ−1) tends to K(p,q,β) as ℓ tends to infinity. "
                + "At positive cap the exponentially decaying correction at ℓβ tends to zero. "
                + "At zero cap the quotient is constant for ℓ unequal to one.",
                DescribeRole.Theorem),
            Entry("sharp-margin", "exact_margin_isGreatest", "Optimal constant over natural degrees",
                "For real 1 < p < q and β ≥ 0, K(p,q,β) is the greatest real c such that "
                + "G(p,q,v) ≤ nG(p,q,β)−(n−1)c for all natural n ≥ 2 and all real "
                + "0 ≤ v ≤ nβ. Taking v = nβ and n tending to infinity forces c ≤ K(p,q,β).",
                DescribeRole.Theorem),
            Entry("sharp-relative-margin", "exact_relative_margin_isGreatest", "Optimal relative margin",
                "For the same p, q and β, the greatest η for which the bound holds with "
                + "c = ηG(p,q,β) is K(p,q,β)/G(p,q,β). The factor G(p,q,β) is positive. "
                + "At β = 0 the relative margin is one.",
                DescribeRole.Theorem))));

    private static DocumentBlock Entry(string id, string declaration, string title, string prose,
        DescribeRole role) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Wu),
            Blocks(Paragraph(Text(prose))), role);
}
