using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.Wigner;

internal sealed class MixedQCSRatioDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Analysis/Wigner/MixedQCSRatio.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ContinuousObservables/arnhem2026wignerqcs");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact commutator and purity normalization for the mixed Wigner profiles.",
        H("MixedQCSRatio"),
        Blocks(
            Entry("schwartz-commutator-traces", "schwartz_commutator_traces", "Schwartz commutator traces",
                "For a jointly Schwartz kernel with real Schwartz Wigner transform, both weak-commutator squared traces equal 2 pi times the corresponding partial-derivative squared integrals, with dq dp.", DescribeRole.Theorem),
            Entry("exact-wigner-mass-weak-commutator-bound", "exact_wigner_mass_weak_commutator_bound", "Exact wigner mass weak commutator bound",
                "For every real N at least one and every real E greater than zero, there exist jointly Schwartz position kernel and real Schwartz Wigner function with exact absolute mass N. The integral operator is positive and trace class with trace one and finite photon expectation. The two Hilbert–Schmidt commutator operators realize the full first position pairing and the Schwartz momentum pairing. The purity is positive and their squared trace sum is strictly less than 2 E times purity.", DescribeRole.Theorem))));

    private static DocumentBlock Entry(string id, string declaration, string title, string statement,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(statement))), role);
}
