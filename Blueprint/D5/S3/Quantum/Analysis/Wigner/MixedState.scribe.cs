using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.Wigner;

internal sealed class MixedStateDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Analysis/Wigner/MixedState.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumStates/arnhem2026wignerqcs");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Positive trace-one realization of the exact thermal-packet Wigner mixtures.",
        H("MixedState"),
        Blocks(
            Entry("thermal-packet-state", "thermal_packet_state", "Thermal packet state",
                "With the stated positive width, nonempty finite packet count, normalized packet vector and convex weights, the affine mixture is a positive trace-class operator of trace one.", DescribeRole.Theorem),
            Entry("exact-wigner-mass-state", "exact_wigner_mass_state", "Exact wigner mass state",
                "For each prescribed mass and positive threshold, the exact translated profile is realized by a positive trace-one integral operator.", DescribeRole.Theorem))));

    private static DocumentBlock Entry(string id, string declaration, string title, string statement,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(statement))), role);
}
