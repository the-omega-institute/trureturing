using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Riemannian;

internal sealed class SphericalHeightBasinDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/Riemannian/SphericalHeightBasin.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact angular dynamics and forward convergence for normalized spherical height descent.",
        H("Forward basins of the normalized spherical height step"),
        Blocks(
            Node("turning", "Turning angle", "turning", DescribeRole.Definition,
                "For a real step size η and signed angle r, A(r) = arctan(η sin r)."),
            Node("radial-step", "Unsigned radial update", "radialStep", DescribeRole.Definition,
                "The unsigned update is G(r) = |r − A(r)|."),
            Node("meridian", "Signed meridian coordinates", "meridian", DescribeRole.Definition,
                "For vectors p and u and real r, the meridian point is −cos(r)p + sin(r)u."),
            Node("radius", "Angular distance to the south pole", "radius", DescribeRole.Definition,
                "The radius of x is arccos(−⟨p,x⟩)."),
            Node("reversal-radius", "Reversal boundary", "reversalRadius", DescribeRole.Definition,
                "For η > 1 the reversing interval ends at arccos(1/η)."),
            Node("step-meridian", "Exact signed meridian update", "step_meridian", DescribeRole.Theorem,
                "For orthogonal unit p and u and all real η and r, the frozen normalized step sends the meridian point at r to the meridian point at r − A(r). The frozen norm formula gives the normalization factor √(1 + (η sin r)²), and the sine and cosine subtraction formulas give both coefficients."),
            Node("exists-meridian", "Transverse direction of every nonpolar start", "exists_meridian", DescribeRole.Theorem,
                "Every unit x distinct from both unit poles has radius strictly between zero and π and admits an orthogonal unit direction u with x = −cos(r)p + sin(r)u. The direction is obtained by normalizing x − ⟨p,x⟩p, so this construction applies in every real inner-product space admitting the given point."),
            Node("radius-step", "Exact radius recurrence", "radius_step", DescribeRole.Theorem,
                "For a unit axis and point and nonnegative step size, the radius after one normalized step is G of the old radius. This includes both fixed poles."),
            Node("radial-drop", "Strict radial descent through step size two", "radialStep_lt_self", DescribeRole.Theorem,
                "For 0 < η ≤ 2 and 0 < r < π, the turn is positive and strictly less than 2r by the sine and arctangent bounds. Hence G(r) < r."),
            Node("reversal-criterion", "Exact reversing interval", "turning_gt_radius_iff", DescribeRole.Theorem,
                "For η > 1 and radius in (0,π), A(r) > r exactly when r < arccos(1/η). Below π/2 tangent is strictly ordered, and comparing η sin r with tan r reduces to comparing cos r with 1/η. At and above π/2 the turn is smaller than r."),
            Node("inner-invariant", "Invariant reversing interval", "radialStep_inner", DescribeRole.Theorem,
                "When η > 1 and 0 < r < arccos(1/η), G(r) = A(r) − r lies strictly inside the same open interval. The turning function increases up to its value r₀ at the endpoint r₀."),
            Node("radial-convergence", "Radial convergence for small steps", "radial_tendsto_zero", DescribeRole.Theorem,
                "For 0 < η ≤ 2 and r in [0,π), repeated G updates converge to zero. The sequence decreases weakly, is bounded below, and its limit is fixed by continuity. Strict radial descent excludes every positive limit below π."),
            Node("south-convergence", "Norm convergence to the south pole", "tendsto_south", DescribeRole.Theorem,
                "For 0 < η ≤ 2, every unit start other than the north pole converges to −p in the ambient norm. The distance of a unit iterate to −p equals √(2 − 2 cos r), which tends to zero."),
            Node("outer-step", "Outer branch", "outerStep", DescribeRole.Definition,
                "The outer branch is H(r) = r − A(r)."),
            Node("outer-bijection", "Increasing bijection on the outer interval", "outerStep_bijective", DescribeRole.Theorem,
                "For η > 1, H is strictly increasing on [r₀,π] and maps that interval bijectively onto [0,π]. Its derivative is 1 − η cos r/(1 + (η sin r)²), positive on the interior because cos r < 1/η. Continuity and the endpoint values give surjectivity."),
            Paragraph(Text("The normalized tangent recursion and its turning angle appear for scale-invariant losses in Graldi–Orvieto–Koloskova, arXiv:2611.29579v1, Proposition 2.2. Appendix D, Proposition D.1 treats a linear spherical objective within its stated small-step regime. Boumal–Absil–Cartis, arXiv:1605.08101v2, Theorem 5 proves approximate stationarity under the fixed-step retraction assumptions there. The exact scalar dynamics and basin classification here follow independently from the frozen step and the displayed real-variable argument."))),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Geometry/Riemannian/SphericalHeightRetraction"))]));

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
