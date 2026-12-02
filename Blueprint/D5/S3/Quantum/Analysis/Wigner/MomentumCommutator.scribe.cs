using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.Wigner;

internal sealed class MomentumCommutatorDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Analysis/Wigner/MomentumCommutator.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ContinuousObservables/arnhem2026wignerqcs");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The weak one-mode momentum commutator for Schwartz position kernels.",
        H("MomentumCommutator"),
        Blocks(
            Entry("momentumtest", "momentumTest", "Momentum Test",
                "Schrödinger momentum on Schwartz functions is minus i times the first derivative.", DescribeRole.Definition),
            Entry("momentum-commutator-kernel", "momentum_commutator_kernel", "Momentum commutator kernel",
                "For a jointly Schwartz kernel the weak momentum commutator on Schwartz tests is represented by the kernel minus i times the derivative in direction (1,1).", DescribeRole.Theorem),
            Entry("oscillatortest", "oscillatorTest", "Oscillator Test",
                "The oscillator differential expression on Schwartz functions is one half of minus the second derivative plus x² times the function.", DescribeRole.Definition),
            Entry("oscillatorkernel", "oscillatorKernel", "Oscillator Kernel",
                "The oscillator differential expression acts in the output variable of the jointly Schwartz kernel.", DescribeRole.Definition),
            Entry("oscillator-kernel-pair", "oscillator_kernel_pair", "Oscillator kernel pair",
                "Integration by parts transfers the oscillator action on the output kernel variable to the Schwartz test in the operator pairing.", DescribeRole.Theorem))));

    private static DocumentBlock Entry(string id, string declaration, string title, string statement,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(statement))), role);
}
