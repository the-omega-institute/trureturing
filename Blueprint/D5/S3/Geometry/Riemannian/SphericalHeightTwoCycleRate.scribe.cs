using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Riemannian;

internal sealed class SphericalHeightTwoCycleRateDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Riemannian/SphericalHeightTwoCycleRate";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact radial and same-parity norm rates for the supercritical spherical height two-cycle.",
        H("Convergence rates for the spherical height two-cycle"),
        Blocks(Describe.Lean(
            DescribeId.Create("supercritical-orbit-rate"),
            DeclarationHandle.Create(Module + ".supercritical_orbit_rate"),
            H("Finite landing and sharp rates of the normalized orbit"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("Let p and x be unit vectors in a real inner product space, with x distinct from p. Take η > 2 and assume the initial radius avoids every indexed south-arrival radius bₖ. Let Xₙ be the nth iterate of the normalized height step, aₙ its angular radius from −p, q the critical radius, and eₙ = aₙ − q. At every index, aₙ is exactly the nth iterate of r ↦ |r − arctan(η sin r)| applied to the initial radius.")),
                Paragraph(Text("For s(t) = (1 + √(1 + 2t²))/2, set m(t) = s(t)/(s(t) − 1)² − 1. This multiplier is strictly decreasing for t > 2 and has values in (−1,1) there. Its unique zero is η₀ = √(4 + 2√5), which lies above 2. Set φ = (1 + √5)/2 and K = √φ(1 + 1/(2φ²)).")),
                Paragraph(Text("Either some a_N equals q, with X_{N+1} distinct from X_N, X_{N+2} = X_N and a_{N+n} = q at every later index, or every aₙ differs from q and aₙ converges to q. In the second case e_{n+1}/eₙ tends to m(η). At η = η₀ the ratio e_{n+1}/eₙ² tends to −K, where K is positive.")),
                Paragraph(Text("In the nonlanding case the basin classification gives an index k with initial radius in (bₖ,bₖ₊₁) and an orthogonal unit direction u that represents the initial point on its meridian. For each fixed parity j in {0,1}, set v = (−1)^{k+j}u and let dₙ be the norm distance from X_{2n+j} to the point at radius q on the meridian with direction v. If η differs from η₀, then d_{n+1}/dₙ tends to m(η)² in (0,1). At η = η₀, d_{n+1}/dₙ⁴ tends to the positive constant K³.")),
                Paragraph(Text("The critical latitude satisfies A(q) = 2q by the basin theorem for the orbit's orthogonal unit directions. Thus the reversing scalar update near q is A(r) − r, with slope m(η) at q. At the zero of that slope its first nonzero coefficient is the negative quadratic coefficient −K. Composing two steps gives the squared multiplier in the ordinary case and a fourth-order term with absolute coefficient K³ in the exceptional case. The tail meridian identity fixes the direction for each parity. On this meridian the chord length divided by the absolute radial error tends to one, which transfers the radial rates to the ambient norm."))),
            DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Geometry/Riemannian/SphericalHeightBasin")),
         DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Geometry/Riemannian/SphericalHeightRetraction"))]));
}
