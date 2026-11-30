using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Divergence.SpectralReadout;

internal sealed class GaussianReadoutIdentificationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact Gaussian readouts determine the absolute spectrum at bounded dimension.",
        H("Identification from Gaussian spectral readouts"), Blocks(
            Describe.Lean(DescribeId.Create("absolute-multiplicity-identification"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Divergence/SpectralReadout/GaussianReadoutIdentification."
                    + "absMultiplicity_eq_of_hermitian_readouts_eq"),
                H("Finite Gaussian spectral identification"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Divergence/liushi2026hockeystickreadout")),
                Blocks(
                    Paragraph(Text("Let the two Hermitian contrast matrices have equal trace and dimension at most d. "
                        + "Equality of their exact Gaussian spectral readings at any 2d distinct positive inverse widths "
                        + "forces equality of every nonzero absolute eigenvalue multiplicity.")),
                    Paragraph(Text("The equal trace cancels the linear part of Liu and Shi's equation (5). "
                        + "Oddness of the error function groups positive and negative eigenvalues by magnitude. "
                        + "The remaining difference vanishes at zero. Rolle's theorem gives distinct positive zeros "
                        + "of its derivative, an exponential sum in the squared inverse width. "
                        + "The zero bound for exponential sums then forces all multiplicity differences to vanish.")),
                    Paragraph(Text("For two density pairs at the same threshold, the contrast trace is fixed. "
                        + "It and the absolute eigenvalue multiplicities determine the positive-part trace. "
                        + "The theorem uses exact scalar population readings. Estimation from noisy or rounded readings "
                        + "requires a quantitative stability bound."))),
                DescribeRole.Theorem))));
}
