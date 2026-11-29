using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.Wigner;

internal sealed class OscillatorEnergyDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Analysis/Wigner/OscillatorEnergy.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ContinuousObservables/arnhem2026wignerqcs");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite photon expectation for one-mode Schwartz position kernels.",
        H("OscillatorEnergy"),
        Blocks(
            Entry("one-mode-hermite-tests", "one_mode_hermite_tests", "One mode hermite tests",
                "The physical Hermite functions with unit mass, frequency and Planck parameter are Schwartz, are normalized in L², obey the oscillator eigenvalue equation n+1/2 and form an orthonormal family.", DescribeRole.Theorem),
            Entry("one-mode-oscillator-basis", "one_mode_oscillator_basis", "One mode oscillator basis",
                "The physical normalized Hermite eigenfunctions form a complete Hilbert basis in complex position L².", DescribeRole.Theorem),
            Entry("oscillator-weighted-diagonal-summable", "oscillator_weighted_diagonal_summable", "Oscillator weighted diagonal summable",
                "Three actions of the oscillator on the output kernel yield a summable bound on the n-weighted diagonal of a jointly Schwartz integral kernel in the specified normalized eigenfunctions.", DescribeRole.Theorem),
            Entry("finitephotonexpectation", "FinitePhotonExpectation", "Finite Photon Expectation",
                "There exists a complete normalized physical Hermite Hilbert basis with the stated pointwise functions and oscillator eigenvalues n+1/2 in which the sum of n times the real diagonal of the operator is summable.", DescribeRole.Definition),
            Entry("schwartz-kernel-finite-photon-expectation", "schwartz_kernel_finite_photon_expectation", "Schwartz kernel finite photon expectation",
                "Every jointly Schwartz integral kernel has finite photon expectation in the physical oscillator basis.", DescribeRole.Theorem))));

    private static DocumentBlock Entry(string id, string declaration, string title, string statement,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(statement))), role);
}
