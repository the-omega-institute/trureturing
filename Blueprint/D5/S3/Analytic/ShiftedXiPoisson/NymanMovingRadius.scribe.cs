using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanMovingRadiusDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/ShiftedXiPoisson/NymanMovingRadius";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Dilating a fixed finite gap shape",
        H("Dilating a fixed finite gap shape"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("higher-remainder-mass-dilate-bounds"),
                DeclarationHandle.Create(Module + ".higherRemainderMass_dilate_bounds"),
                H("Uniform comparison of integrated remainders under gap dilation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix a positive depth parameter a, a finite nonempty real gap vector p, "
                        + "and a positive dilation c. At every order k, the integrated remainder "
                        + "at cp lies between min(1, 1/c) and max(1, 1/c) times "
                        + "(c²)ᵏ times the integrated remainder at p. This includes order zero "
                        + "and vectors with zero coordinates.")),
                    Paragraph(Text(
                        "Scaling all squared gap rates by c² and the integration variable by c "
                        + "multiplies the gap remainder by (c²)ᵏ. The positive depth remainder "
                        + "decreases in its argument s. For a positive depth order, its product "
                        + "with s increases by the adjacent depth identity. This gives a pair "
                        + "of integral bounds after the change of variables. At a fixed "
                        + "integration argument, monotonicity of the gap remainder gives "
                        + "the tighter comparison on one side of c = 1."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("higher-remainder-mass-moving-critical-limit"),
                DeclarationHandle.Create(Module + ".higherRemainderMass_moving_critical_limit"),
                H("The normalized critical limit for dilations tending to one"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Start from a critical gap vector with maximal depth and squared-gap "
                        + "rates b and v satisfying bv = 1. Write d+1 and g+1 for their "
                        + "multiplicities. For any sequence of dilations cₖ tending to "
                        + "one, the integrated remainder at cₖp divided by (cₖ²)ᵏ k^(d+g) "
                        + "tends to the fixed critical constant "
                        + "a^(−m)b^L P_D P_G/(√b d! g!).")),
                    Paragraph(Text(
                        "The uniform dilation comparison bounds the normalized remainder "
                        + "between two multiples of the fixed-shape normalized remainder. "
                        + "The dilations are eventually positive and both factors tend to one. "
                        + "Common dilations preserve "
                        + "the relative gap coordinates and the multiplicities of tied rates."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanCriticalPairing")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanFiniteGapMovingDepth")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanHigherGapCorrections"))
        ]));
}
