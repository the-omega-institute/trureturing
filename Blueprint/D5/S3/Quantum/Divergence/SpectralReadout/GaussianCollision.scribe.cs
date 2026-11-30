using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Divergence.SpectralReadout;

internal sealed class GaussianCollisionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finitely many prescribed Gaussian readouts admit exact collisions in unrestricted dimension.",
        H("Exact collisions for Gaussian spectral readouts"), Blocks(
            Describe.Lean(DescribeId.Create("finite-width-collision"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Divergence/SpectralReadout/GaussianCollision."
                    + "exists_gaussian_readout_collision"),
                H("Arbitrarily different divergences with identical readouts"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Divergence/liushi2026hockeystickreadout")),
                Blocks(
                    Paragraph(Text("Fix a threshold γ ≥ 1 and a finite set of positive inverse widths. "
                        + "For every ε > 0 there are two pairs of diagonal density matrices in a common finite dimension. "
                        + "Their Gaussian spectral readouts agree at every prescribed width. "
                        + "The first pair's hockey-stick divergence lies strictly between zero and ε, "
                        + "and the second pair's divergence is one.")),
                    Paragraph(Text("The proof chooses small positive spectral coordinates whose readout derivatives form a basis. "
                        + "A local implicit function adjusts those coordinates as the remaining mass is distributed "
                        + "over many identical eigenvalues. Opposite signs pair the positive and negative masses, "
                        + "and one common coordinate fixes the contrast trace.")),
                    Paragraph(Text("The result concerns the exact scalar population readings of equation (5). "
                        + "For observers restricted to those readings, the supremum of the worst-case absolute estimation "
                        + "error over finite dimensions is at least one half. A uniform dimension bound permits "
                        + "the spectrum identification proved in the companion module."))),
                DescribeRole.Theorem))));
}
