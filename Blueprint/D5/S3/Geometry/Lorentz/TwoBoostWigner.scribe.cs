using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Lorentz;

internal sealed class TwoBoostWignerDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/Lorentz/TwoBoostWigner.";
    private static readonly LibraryNoteRef VelocityComposition =
        LibraryNoteRef.Create("D5/L/LieTheory/odonnellvisser2011velocitycomposition");
    private static readonly LibraryNoteRef RapiditySpace =
        LibraryNoteRef.Create("D5/L/LieTheory/rhodessemon2005rapidityspace");
    private static readonly LibraryNoteRef MaximumArea =
        LibraryNoteRef.Create("D5/L/LieTheory/alekseeva2009maximumarea");
    private static readonly LibraryNoteRef PolarRotation =
        LibraryNoteRef.Create("D5/L/LieTheory/berryvisser2021lorentzboosts");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The active spin product realizes the full joint image of resultant rapidity and signed Wigner rotation.",
        H("Signed Wigner rotation for two planar boosts"),
        Blocks(
            Definition("rotation", "rotation", "Real spin rotation",
                "Use the real rotation with first column (cos t, sin t) and second column (−sin t, cos t)."),
            Definition("axial-boost", "axialBoost", "Axial spin boost",
                "For full rapidity a the diagonal entries are exp(a/2) and exp(−a/2)."),
            Definition("tilted-boost", "tiltedBoost", "Tilted spin boost",
                "Conjugate the axial boost of full rapidity b by the real rotation through θ/2."),
            Definition("product", "product", "Ordered boost product",
                "The tilted boost multiplies the axial boost on the left."),
            Definition("center", "center", "Circle center",
                "A is the product of the hyperbolic cosines of the two half-rapidities."),
            Definition("amplitude", "amplitude", "Circle radius",
                "B is the product of the hyperbolic sines of the two half-rapidities."),
            Definition("phase-point", "phasePoint", "Spin phase point",
                "Use the complex number with real part A + B cos θ and imaginary part B sin θ."),
            Definition("radius", "radius", "Radial coordinate",
                "Take the norm of the spin phase point."),
            Definition("half-angle", "halfAngle", "Signed half-angle",
                "Take the principal complex argument of the spin phase point."),
            Definition("residual", "residual", "Positive factor",
                "Multiply the real product on the right by the rotation through the negative half-angle."),
            Definition("spin-product", "spinProduct", "Product in the Pauli cover",
                "Use the calibrated axial boost and y rotation in the same order as in the real product."),
            Entry("polar", "polar", "Physical polar reconstruction",
                "For nonnegative full rapidities, half the trace and half the lower-minus-upper off-diagonal difference give the phase coordinates. The real coordinate is at least cosh((a − b)/2), which is at least one. Divide both coordinates by ρ to obtain the cosine and sine of φ. Both real boosts are positive definite of determinant one. Their product has a unique polar form with principal φ, namely P O(φ) with P positive definite of determinant one and trace 2ρ. Its real entries embed into the frozen Pauli action, where the product fixes the Y axis and the polar rotation sends +Z toward +X for positive 2φ. The rest time is half the trace of M Mᵀ, equal to 2ρ² − 1 and to cosh a cosh b + sinh a sinh b cos θ.",
                RapiditySpace, VelocityComposition),
            Entry("reversal", "reversal_and_rapidity", "Reversal and calibrated rapidity",
                "Reversing the boost order transposes the product, conjugates the positive factor by the inverse rotation, and reverses the signed rotation. The positive-factor trace and rest time are preserved. There is exactly one nonnegative γ with ρ = cosh(γ/2) and the same time-time entry as the frozen axial boost of rapidity γ.",
                PolarRotation),
            Entry("joint-image", "joint_image", "Joint circle and all directions",
                "For B > 0, a pair (ρ, φ) is attained exactly when ρ > 0, |φ| < π/2, and the squared distance from (ρ cos φ, ρ sin φ) to (A, 0) is B². A representative in (−π, π] has its cosine and sine given by the displacement divided by B. The attaining real directions are exactly its translates by integer multiples of 2π.",
                RapiditySpace),
            Entry("zero-amplitude", "zero_amplitude", "Zero amplitude",
                "If B is zero, every direction has ρ = A and φ = 0."),
            Entry("signed-fibers", "signed_fibers", "Radial roots at a fixed signed angle",
                "The attainable half-angles have absolute value at most arcsin(B/A). For each such angle the two positive radial roots are A cos φ plus and minus the square root of B² − A² sin² φ. Their product is A² − B² and they coincide exactly at the angular bounds. The tangent directions satisfy cos θ = −B/A and the joint image determines the sine for each sign. The paired Lorentz factors satisfy (G+1)(G′+1) = (cosh a + cosh b)² and join at G = cosh a + cosh b − 1.",
                MaximumArea, VelocityComposition),
            Entry("radial-fibers", "radial_fibers", "Signed angles at a fixed radius",
                "The radial interval is [A−B, A+B]. At each radius the two half-angles are the opposite signs of arccos((ρ² + A² − B²)/(2Aρ)). They coincide at the collinear endpoints, which are cosh((a−b)/2) and cosh((a+b)/2). The collinear rapidities are |a−b| and a+b. Equal nonzero rapidities give radius one and zero net rapidity in the opposing direction.",
                VelocityComposition))));

    private static DocumentBlock Definition(string id, string declaration, string title, string statement) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement))), DescribeRole.Definition);

    private static DocumentBlock Entry(string id, string declaration, string title, string statement,
        params LibraryNoteRef[] acknowledgements) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(acknowledgements),
            Blocks(Paragraph(Text(statement))), DescribeRole.Theorem);
}
