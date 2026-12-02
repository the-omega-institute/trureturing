using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.Wigner;

internal sealed class MixedStateDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Analysis/Wigner/MixedState.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ContinuousObservables/arnhem2026wignerqcs");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Positive trace-one realization of the exact thermal-packet Wigner mixtures.",
        H("MixedState"),
        Blocks(
            Entry("thermal-packet-state", "thermal_packet_state", "Thermal packet state",
                "For thermal width s ≥ 1, a positive packet count k, a unit position L² vector represented almost everywhere by the packet wavefunction, any real spacing, and t in [0,1], the mixture with weights 1 − t/2 and t/(2k) defines a positive trace-class operator of trace one.", DescribeRole.Theorem),
            Entry("exact-wigner-mass-state", "exact_wigner_mass_state", "Exact wigner mass state",
                "For each real absolute mass N ≥ 1 and positive squared threshold E, a positive trace-one integral operator realizes the exact translated profile with positive squared integral and a summed derivative square integral less than 2 E times that integral.", DescribeRole.Theorem))));

    private static DocumentBlock Entry(string id, string declaration, string title, string statement,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(statement))), role);
}
