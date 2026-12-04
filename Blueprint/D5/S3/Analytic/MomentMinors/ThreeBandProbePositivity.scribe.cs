using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.MomentMinors;

internal sealed class ThreeBandProbePositivityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite probe positivity of a three-band autocorrelation has an exact amplitude threshold.",
        H("Sharp positivity of three-band probe matrices"),
        Blocks(Describe.Lean(
            DescribeId.Create("three-band-relative-gram-sharp"),
            DeclarationHandle.Create("D5/S3/Analytic/MomentMinors/ThreeBandProbePositivity.relative_gram_sharp"),
            H("Sharp relative Gram bounds over all real probes"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("Take a nonzero square-integrable complex generator supported almost everywhere in an interval shorter than the band separation L. Normalize its autocorrelation by its squared integral norm. Add side bands shifted by L and minus L, with conjugate phases of unit modulus and common nonnegative amplitude r.")),
                Paragraph(Text("For n real probes, each translated generator occupies at most one site in a fiber modulo L. Sort the occupied sites. Two sites separated by one period are consecutive in that order. The nearest-neighbor product for the sorted vector therefore bounds the original adjacent products after taking absolute values. Apply the finite Dirichlet path bound and integrate over one period.")),
                Paragraph(Text("Write c for the cosine of pi divided by n plus one. The probe matrix lies between one minus twice r c and one plus twice r c times the central-band matrix, in positive semidefinite order. Consecutive period probes attain both bounds through the sine path vector with the respective phase and alternating sign. For n at least two, every probe matrix of order n is positive semidefinite exactly when r is at most the reciprocal of twice c.")),
                Paragraph(Text("The all-order positivity limit restricts r to at most one half. A stationary determinantal point-process interpretation also requires an admissible occupation."))),
            DescribeRole.Theorem))));
}
