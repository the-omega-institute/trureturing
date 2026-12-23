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
            Paragraph(Text("When a and b denote boost magnitudes in the physical convention, a, b ≥ 0. " +
                "The reconstruction and joint image also allow signed real a and b, with θ measured from the " +
                "first boost axis to the second in the oriented (Z, X) plane.")),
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
            Definition("amplitude", "amplitude", "Signed circle coefficient",
                "B is the product of the hyperbolic sines of the two half-rapidities. The circle radius is |B|."),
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
                "For all real a, b, θ, half the trace and half the lower-minus-upper off-diagonal difference " +
                "give the phase coordinates. The real coordinate is at least A − |B| = " +
                "min(cosh((a − b)/2), cosh((a + b)/2)) ≥ 1. Dividing the coordinates by ρ gives the cosine " +
                "and sine of φ with |φ| < π/2. Both real boosts are positive definite of determinant one. " +
                "Their product M has a unique factorization P O(φ) in this principal range with P positive " +
                "definite, determinant one and trace 2ρ. In the active Pauli action, the product fixes the " +
                "Y axis and the rotation sends eZ to cos Ω eZ + sin Ω eX, so the signed spatial angle is Ω = 2φ. " +
                "The rest time is tr(M Mᵀ)/2 = 2ρ² − 1 = cosh a cosh b + sinh a sinh b cos θ. " +
                "The phase coordinates, forward time formula and polar rotation have literature counterparts " +
                "in Rhodes and Semon, O’Donnell and Visser, and Berry and Visser, respectively. " +
                "The reconstruction here verifies them in the stated real Pauli convention.",
                RapiditySpace, VelocityComposition, PolarRotation),
            Entry("reversal", "reversal_and_rapidity", "Reversal and calibrated rapidity",
                "For all real a, b, θ, reversing boost order transposes the real product and conjugates P " +
                "by the inverse rotation, as in the polar reversal of Berry and Visser. It sends Ω to −Ω " +
                "and preserves the positive-factor trace and rest time. The unique resultant magnitude is " +
                "γ = 2 arcosh ρ ≥ 0 with ρ = cosh(γ/2). The time-time entry G = cosh γ equals that of the " +
                "axial boost of rapidity γ. This calibrates the magnitude within the prescribed plane.",
                PolarRotation),
            Entry("joint-image", "joint_image", "Joint circle and all directions",
                "For all real a and b, (ρ, φ) is attained exactly when ρ > 0, |φ| < π/2 and the squared " +
                "distance from (ρ cos φ, ρ sin φ) to (A, 0) is B². At B = 0 the phase point is the positive " +
                "real A, so every θ attains the singleton (A, 0). At B ≠ 0 the principal direction t in " +
                "(−π, π] has cosine and sine given by the displacement divided by signed B. Every attaining " +
                "θ is t + 2πn for an integer n. The negative-real seam of this normalized displacement is " +
                "represented by t = π. For B < 0, writing the phase point with |B| instead uses θ + π " +
                "in its cosine and sine. The forward circle appears in Rhodes and Semon. The inverse here " +
                "classifies all signed direction classes for the physical pair (γ, Ω) = (2 arcosh ρ, 2φ).",
                RapiditySpace),
            Entry("signed-fibers", "signed_fibers", "Radial roots at a fixed signed angle",
                "For real a and b with B > 0, the attainable half-angles satisfy |φ| ≤ arcsin(B/A), " +
                "with Ω = 2φ. At each such φ the positive radial roots are A cos φ ± √(B² − A² sin² φ). " +
                "They give exactly two distinct resultant rapidities and two directions modulo 2π in the " +
                "strict interior, and one repeated root and one direction class at either angular endpoint. " +
                "Their product is A² − B². At tangency cos θ = −B/A, and sin θ = ρ sin φ/B gives the sign " +
                "and distinguishes the two tangent directions. The paired Lorentz factors G = 2ρ² − 1 " +
                "satisfy (G+1)(G′+1) = (cosh a + cosh b)² and join at G = cosh a + cosh b − 1. " +
                "O’Donnell and Visser give the forward angular formula and an equivalent scalar relation. " +
                "Alekseeva’s unsigned extremum concerns nondegenerate hyperbolic triangles with fixed sides " +
                "|a| and |b| and included angle π − |t| for principal t with 0 < |t| < π. " +
                "The signed realizations and their direction classes use the joint inverse above.",
                MaximumArea, VelocityComposition),
            Entry("radial-fibers", "radial_fibers", "Signed angles at a fixed radius",
                "For real a and b with B > 0, the radial interval is [A − B, A + B]. At each interior " +
                "radius the two distinct half-angles are ±arccos((ρ² + A² − B²)/(2Aρ)). " +
                "The corresponding signed spatial angles are twice these values. The signs coincide at " +
                "zero precisely at the collinear endpoints. The opposing class t = π gives ρ = " +
                "cosh((a − b)/2) and γ = |a − b|. The aligned class t = 0 gives ρ = cosh((a + b)/2) " +
                "and γ = |a + b|. Equal nonzero rapidities give ρ = 1 and γ = 0 in the opposing direction.",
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
