using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis.ExponentialRadialCoordinates;

internal sealed class RadialKeplerCollisionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analysis/ExponentialRadialCoordinates/RadialKeplerCollision.";
    private static readonly LibraryNoteRef CycloidSource =
        LibraryNoteRef.Create("D5/L/Analysis/slepianphilcox2021cycloidalcollapse");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Remaining time for radial Kepler fall",
        H("Remaining time for radial Kepler fall"),
        Blocks(
            Item("cycloidal_remainingTime", "Eliminating the closed cycloidal parameter",
                "In Quantum Geometry §24.6, ρ = r/r₀ and s = t/tff. The Lean radius and time have the same dimensionless functions after division by 2M and by cycloidalTime M π, respectively, for M > 0. Equation (2) of Slepian and Philcox uses the half-angle η/2. On 0 ≤ η ≤ π, arcsin √ρ is the complementary half-angle (π−η)/2 and √(ρ(1−ρ)) = (sin η)/2. Thus the remaining time fraction τ = 1−s is (2/π)(arcsin √ρ−√(ρ(1−ρ))). This includes release at η = 0 and collision at η = π.",
                CycloidSource),
            Item("normalizedProfile_hasSum", "The weighted central-binomial series",
                "Divide the remaining time at positive radius by ρ√ρ and assign coefficient a₀ at collision. The result has absolutely convergent series Σ aₙρⁿ on 0 ≤ ρ ≤ 1, with aₙ = 4bₙ/[π(2n+3)] and bₙ = choose(2n,n)/4ⁿ. The derivative of half the arcsine difference at x = √ρ is x²/√(1−x²). Integrate the existing binomial kernel termwise on compact intervals below x = 1. The recurrence for bₙ bounds aₙ by (4/π)(bₙ−bₙ₊₁), so telescoping gives uniform absolute convergence up to release."),
            Item("normalizedTail_spec", "Continuous and strictly increasing normalized tails",
                "For every natural N, subtract the terms of degree below N and divide the error by ρᴺ at positive radius. The shifted series Σ a_(N+k)ρᵏ, extends this quotient continuously to collision. All its coefficients are positive, and the degree-one term gives strict increase on the full closed interval. The endpoint values are a_N at collision and 1−P_N(1) at release."),
            Item("sharp_remainder_bounds", "Optimal constants at every truncation order",
                "The uniform error lies between Lρᴺ and Uρᴺ exactly when L ≤ a_N and U ≥ 1−P_N(1). The lower constant follows from the collision limit of the normalized tail, and the upper constant is attained at release. For the optimal constants both inequalities are strict at interior radii. At collision the unnormalized error is zero for N > 0, while for N = 0 the lower bound is attained and the upper bound is strict."),
            Item("remainingTime_bounds", "The direct collision exponent estimate",
                "At N = 0 the optimal constants give (4/(3π))ρ√ρ ≤ τ ≤ ρ√ρ. The ratio τ/(ρ√ρ) tends to 4/(3π) at collision and equals one at release. The time and both sides vanish at collision.")
        )));

    private static DocumentBlock Item(string name, string title, string explanation, params LibraryNoteRef[] acknowledgements) =>
        Describe.Lean(DescribeId.Create(name.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(acknowledgements), Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);
}
