using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.MomentMinors;

internal sealed class ThreeBandProbeLiftsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The absolute determinant contrast at the first distinguishing order has an exact maximum over all real probe tuples.",
        H("Optimal three-band phase contrast over arbitrary probes"),
        Blocks(Describe.Lean(
            DescribeId.Create("three-band-global-sharp"),
            DeclarationHandle.Create("D5/S3/Analytic/MomentMinors/ThreeBandProbeLifts.det_sub_global_sharp"),
            H("The sharp absolute contrast and its maximizing probe configurations"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("Let n be at least three and take the first-order width bounds, with (n minus one) w at most L and L strictly below nw. The even profile vanishes at and beyond the support cutoff, is positive on the positive half of the band, and has concave logarithm there. The amplitude r is nonnegative.")),
                Paragraph(Text("Reduce arbitrary probes modulo L and sort the residues. The integer shifts telescope along a permutation. A phase-sensitive term has residuals of one sign, so the sorted configuration admits just the two orientations of the full cycle. Each contributes the product of the profile at the circular gaps, the sign of an n-cycle, an amplitude power, and the phase factor in the corresponding orientation. Repeated residues preclude such a term.")),
                Paragraph(Text("The original lifts determine how many edges lie in side bands. This number is odd and at most n, so their amplitude factor is at most the larger of r and r raised to the largest odd integer at most n. Concavity bounds the remaining product by the equal-gap value. The maximum is twice the larger amplitude factor times the absolute difference of the two phase cosines and the equal-gap product. Equal spacing attains the bound for r at most one. Numbering the probes from zero, shift the odd-indexed equally spaced probes by minus L to attain it for r at least one.")),
                Paragraph(Text("In a stationary determinantal point process the admissible occupation is required to interpret these determinants as correlations."))),
            DescribeRole.Theorem))));
}
