using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Lorentz.NestedShell;

internal sealed class MassCurvatureDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Lorentz/NestedShell/MassCurvature.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How does the exterior mass respond to a compensated redistribution among shells?",
        H("Directional curvature of the Israel mass"),
        Blocks(
            Node("jump", "junction", "One shell",
                "At fixed areal radius R the ordinary positive square-root jump sends interior mass x to x + μ√(1−2x/R) − μ²/(2R). Geometric units set G and c to one.",
                DescribeRole.Definition),
            Node("exterior", "exterior", "Exterior mass",
                "The central mass is fixed. At shell i the proper mass varies as μᵢ + t uᵢ. Applying each jump from the center outward gives the exterior Schwarzschild mass as a function of t.",
                DescribeRole.Definition),
            Node("gap", "gap", "Outgoing root",
                "Scale the outgoing lapse by √R. With an incoming value q at the preceding shell, the outward step is √(Rᵢ−Rᵢ₋₁+q²) − (μᵢ+t uᵢ)/√Rᵢ. The proof recovers the original exterior mass as (R−q²)/2.",
                DescribeRole.Definition),
            Node("result", "exterior_curvature", "Strict second variation",
                "For a nonempty finite stack with positive strictly increasing radii, positive first interior radicand and positive outgoing roots at the reference point, the second derivative of the exterior mass is nonpositive in every proper-mass direction. It vanishes exactly when every proper-mass rate is zero. In this direction every affine proper mass and the full exterior mass curve are constant. A radial gap d>0 contributes d(q′)²/(d+q²)^(3/2) to the second derivative of the outgoing root. If a later shell cancels the first-order mass response, an earlier nonzero direction still contributes through this positive term. A single shell has curvature −u²/R. If two shells share a radius and their proper masses vary oppositely, their combined outgoing root is constant on the ordinary branch. Static support, quantum evolution and Ramsey readout require separate physical input.",
                DescribeRole.Theorem))));

    private static DocumentBlock Node(string id, string name, string title, string explanation, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), role);
}
