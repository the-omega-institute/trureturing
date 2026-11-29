using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.Wigner;

internal sealed class QuadratureDomainsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Analysis/Wigner/QuadratureDomains.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ContinuousObservables/arnhem2026wignerqcs");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Extension of weak momentum commutator pairings to the first Fourier domain.",
        H("QuadratureDomains"),
        Blocks(
            Entry("momentummul", "momentumMul", "Momentum Mul",
                "The full first Schrödinger momentum domain consists of L² vectors whose Fourier transform times the real frequency belongs to L². The action is inverse Fourier transform of that product multiplied by 2 pi.", DescribeRole.Definition),
            Entry("momentum-commutator-extend-from-schwartz", "momentum_commutator_extend_from_schwartz", "Momentum commutator extend from schwartz",
                "A bounded weak momentum commutator pairing on Schwartz tests extends to all pairs in the full first Fourier-multiplier domain by Fourier transport of position graph density.", DescribeRole.Theorem))));

    private static DocumentBlock Entry(string id, string declaration, string title, string statement,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(statement))), role);
}
