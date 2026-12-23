using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.Dephasing;

internal sealed class HesseQutritReversiblePinchingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A mixed qutrit gives a reversible joint realization of eight-dimensional partial pinching.",
        H("Reversible partial pinching with a Hesse qutrit"),
        Blocks(
            Paragraph(Text("Boes, Wilming, Gallego and Eisert, Phys. Rev. X 8, 041016 (2018), give a mixed-ancilla construction for complete dephasing. The Hesse projectors provide a single one-parameter family that realizes partial pinching across the closed physical interval.")),
            Describe.Lean(
                DescribeId.Create("hesse-qutrit-reversible-partial-pinching"),
                DeclarationHandle.Create("D5/S3/Quantum/Measurement/Dephasing/HesseQutritReversiblePinching.qutrit_reversible_partial_pinching"),
                H("A controlled qutrit realizes and reverses partial pinching"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Let eta be a real number in the closed unit interval. The phase z has real part 1−2 eta and imaginary part 2 sqrt(eta(1−eta)). It has modulus one, and the controlled matrix built from eight Hesse projectors is unitary. Encoding adjoins a maximally mixed qutrit and conjugates by that controlled matrix. For every eight-dimensional system matrix, tracing out the encoded qutrit gives the computational-basis pinching interpolation at strength eta. Conjugating the joint output by the adjoint controlled matrix and then tracing out the qutrit returns the original matrix."))),
                DescribeRole.Theorem)
        ), []));
}
