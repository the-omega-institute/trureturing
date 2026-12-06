using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Lorentz.NestedShell;

internal sealed class CompensatedDECBoundsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Lorentz/NestedShell/CompensatedDECBounds.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Can compactness amplify a compensated shell transfer without limit?",
        H("Joint energy and linewidth bounds for two static shells"),
        Blocks(
            Node("stress", "surfaceDEC", "Surface density and pressure",
                "Write l and r for the positive incoming and outgoing Schwarzschild roots. The jumps give 4πRσ=l−r and 16πRp=(l−r)(1/(lr)−1). For a positive surface density in a nonnegative-mass vacuum, σ≥|p| is equivalent to lr≥1/5. Dividing out l−r requires positive proper mass.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(
                    LibraryNoteRef.Create("D5/L/Observer/horvatilijic2007gravastar"))),
            Node("shells", "Pair", "Reference configuration",
                "Set the inner areal radius to one and let y=R₁/R₂ lie strictly between zero and one. Both shells have positive proper mass and obey the surface condition at the reference point. The central Schwarzschild mass is nonnegative. The inner outgoing root x fixes the outer incoming root w=√(1−y+yx²). Write v for the outer outgoing root.",
                DescribeRole.Definition),
            Node("mass", "energy", "Compensated transfer",
                "Add h to the inner proper mass and subtract hx/w from the outer proper mass. The two existing ordinary rest-junction maps then give the exterior mass E(h). Both the radii and the central mass stay fixed. The surface energy condition is imposed at h=0.",
                DescribeRole.Definition),
            Node("readout", "response", "Energy and linewidth",
                "The first readout is −E″(0)/(1−y). Here 1−y is the difference of reciprocal radii in units of the inner radius. The second divides the first by the inner endpoint lapse xv/w. In a clock model with time-dilated proper decoherence rates, this additional division gives the coefficient normalized by the geometric mean linewidth for coincident transfer intervals.",
                DescribeRole.Definition),
            Node("outcome", "sharp", "Sharp upper bounds at every radius ratio",
                "Set X=max(1/5,√(max(0,1−4/(5y)))) and W=1−y+yX². Every admissible pair gives E′(0)=0. Its first readout is strictly below 1/W, and its second is at most 1/(XW). One sequence of positive-mass DEC pairs approaches both values. Differentiation of the nested junction gives E″(0)=−(1−y)v/w³. Eliminating the two surface constraints yields x≥X. Choose a flat center, x=X+t(1−X), and v=(1−t)w+t/(5w), with 0<t<1 tending to zero. Both proper masses remain positive and both surface conditions hold. The written evaluation W=max(1−24y/25,1/5) puts the joint universal corner (5,25) at y=5/6. For the written equality classification, xw² increases strictly with x>0. Equality in the second coordinate forces x=X. Positive outer mass and wv≥1/5 force w²>1/5, so equality requires y<5/6 and x=1/5. The inner surface condition then forces a flat center. Conversely every such flat-center pair with 1/(5w)≤v<w attains the second bound. Extending the calculation to two distinct transfer intervals in an arbitrary stack requires their weighted overlap identity. Radial stability, causal equations of state, coherent shell control and dissipation require additional physical hypotheses.",
                DescribeRole.Theorem))));

    private static DocumentBlock Node(string id, string name, string title, string explanation,
        DescribeRole role, AssessedProvenance? source = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + name), H(title),
            StatementSource.WithoutFormula(), source ?? AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), role);
}
