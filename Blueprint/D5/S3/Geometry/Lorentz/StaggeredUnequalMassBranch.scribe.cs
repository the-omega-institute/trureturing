using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Lorentz;

internal sealed class StaggeredUnequalMassBranchDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Fixed positive unequal masses admit an exact small staggered resonance at every sufficiently small scale on a specified Fourier branch.",
        H("Small staggered resonance at fixed unequal masses"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("strict-unequal-mass-staggered-small-branch"),
                DeclarationHandle.Create("D5/S3/Geometry/Lorentz/StaggeredUnequalMassBranch.strict_unequal_mass_staggered_small_branch"),
                H("The exact unequal-mass branch and its longitudinal symbol"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Use three spatial weights with the first two positive, the third nonnegative, and sum less than one. Fix positive masses with the heavy mass strictly larger, and fix a positive transverse symbol. Put A equal to the light mass square plus the transverse symbol square and B equal to the heavy mass square plus the same square. Set u to the square of the difference between B and A divided by four times B.")),
                    Paragraph(Text("For every sufficiently small positive scale s, the heavy rescaled mass square plus the weight sum is strictly less than one. There is a squared longitudinal symbol U between u and twice u. The heavy momentum has only a transverse component and the output momentum only a longitudinal component, supplied by the principal inverse sine for the scaled squared symbols. The two scalar phases use momenta p and k minus p. The heavy phase equals the light phase plus the massless output phase.")),
                    Paragraph(Text("Any U in the same open interval giving that phase relation equals this U. The positive difference U minus u is at most two times s times u times the sum of twice u and A. The proof isolates a root of the corresponding quadratic. Positivity restores the square root, and the heavy minus massless half angle lies inside the interval on which sine is injective."))),
                DescribeRole.Theorem)
        ), []));
}
