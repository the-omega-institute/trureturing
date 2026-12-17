using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Riemannian;

internal sealed class SphericalHeightRatesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/Riemannian/SphericalHeightRates.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sharp norm rates for normalized spherical height descent through step size two.",
        H("South-pole convergence rates"),
        Blocks(
            Node("height", "Shifted height", "height", DescribeRole.Definition,
                "The shifted height of x relative to p is h = 1 + ⟨p,x⟩."),
            Node("step-denominator", "Height update denominator", "stepDenom", DescribeRole.Definition,
                "The denominator D is √(1 + η²h(2 − h))."),
            Node("step-numerator", "Height update numerator", "stepNumer", DescribeRole.Definition,
                "The numerator B is 1 − h + ηh(2 − h)."),
            Node("height-step", "Exact height update", "height_step", DescribeRole.Theorem,
                "For unit p and x and any real η, D ≥ 1 and the shifted height after one step is 1 − B/D."),
            Node("squared-error", "Squared norm error from shifted height", "norm_sq_eq_twice_height", DescribeRole.Theorem,
                "For unit p and x, the squared norm of x + p is twice the shifted height."),
            Describe.Lean(
                DescribeId.Create("south-convergence-rates"),
                DeclarationHandle.Create("D5/S3/Geometry/Riemannian/SphericalHeightRates.south_convergence_rates"),
                H("Sharp norm rates and finite-arrival persistence"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let p be a unit height axis, let x₀ be a unit start distinct from p, and take 0 < η ≤ 2. Write xₙ for the n-th iterate of the normalized step and eₙ = ‖xₙ + p‖. If some xₖ equals −p, every subsequent iterate equals −p by the fixed-point characterization step_fixed_iff.")),
                    Paragraph(Text("If no iterate equals −p, then eₙ₊₁/eₙ tends to |1 − η| throughout this interval. For 0 < η < 2 with η ≠ 1 this gives the ordinary linear contraction factor. At η = 1 the sharper cubic ratio eₙ₊₁/eₙ³ tends to 1/2. At η = 2 the ordinary ratio tends to 1, while n eₙ² tends to 1/6.")),
                    Paragraph(Text("Unit norm is preserved by step_geometry, and tendsto_south gives convergence to −p. Thus hₙ = eₙ²/2 tends to zero and is positive on nonlanding orbits. Rationalizing the scalar height update yields the ratio limits. At η = 2 the exact height drop divided by hₙ² tends to 12, and hₙ₊₁/hₙ tends to 1. The reciprocal-height increment therefore tends to 12. Telescoping and Cesàro averaging give n hₙ tending to 1/12, yielding the stated norm constant."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Geometry/Riemannian/SphericalHeightBasin")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Geometry/Riemannian/SphericalHeightRetraction"))
        ]));

    private static DocumentBlock Node(string id, string title, string declaration, DescribeRole role, string prose) =>
        Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create(Prefix + declaration),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))),
            role);
}
