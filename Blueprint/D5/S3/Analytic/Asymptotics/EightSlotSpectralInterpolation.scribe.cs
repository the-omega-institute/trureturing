using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Asymptotics;

internal sealed class EightSlotSpectralInterpolationDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Analytic/Asymptotics/EightSlotSpectralInterpolation";
    private const string Digest = "Symmetric amplitude data characterize feasible eight-slot probability spectra.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Gid, Digest, "evidence-not-specified-by-formal-manifest"),
        H("Eight-slot closed survival interpolation"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("eight-slot-spectral-interpolation"),
                DeclarationHandle.Create(Gid + ".eight_slot_spectral_interpolation"),
                H("The real inverse Fourier weights decide grid feasibility"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let a be an even real amplitude table on the residues modulo eight, "
                        + "with a(0)=1. Take w to be the real part of its inverse discrete Fourier "
                        + "transform. The weights sum to one and reproduce a at the eight "
                        + "integer hold residues. Any real weight vector that reproduces the "
                        + "table is equal to w. A probability spectrum exists on the grid "
                        + "exactly when every w(k) is nonnegative.")),
                    Paragraph(Text(
                        "Opposite Fourier terms have opposite imaginary parts, so the inverse "
                        + "is real. Fourier inversion then gives the interpolation and "
                        + "uniqueness. Isolating a(0) in the real inverse formula gives the "
                        + "weight bound w(k)≥(1−∑ⱼ≠₀|a(j)|)/8. In particular a nonzero-time "
                        + "absolute sum at most one suffices for a probability spectrum."))),
                DescribeRole.Theorem))));
}
