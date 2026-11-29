using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.GoldenTomography;

internal sealed class CoalescingPoleNoiseDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An exterior scalar Schur clock has a sharp noise threshold for resolving a split pole.",
        H("Sharp Noise Threshold for a Split Pole"),
        Blocks(Describe.Lean(
            DescribeId.Create("coalescing-pole-noise-threshold"),
            DeclarationHandle.Create(
                "D5/S3/Analytic/GoldenTomography/CoalescingPoleNoise.coalescing_pole_noise_iff"),
            H("The least clock controls the common error budget"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "Compare a single residue m at zero with two residues m/2 at the poles "
                + "plus and minus t, with a shared constant offset. If m and t are positive "
                + "and the sampled clocks have a least element x0 greater than t, one report "
                + "fits both models precisely when its allowed absolute error is at least "
                + "half the gap at x0. Subtracting the responses yields m times t squared "
                + "divided by the product of x and the two pole distances. Each factor "
                + "increases with the clock, so the pointwise midpoint attains the bound."))),
            DescribeRole.Theorem))));
}
