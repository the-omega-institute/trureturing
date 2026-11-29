using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.Wigner;

internal sealed class SmallQCSProfilesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Analysis/Wigner/SmallQCSProfiles.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumStates/arnhem2026wignerqcs");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact phase-space mass and vanishing gradient ratio for Gaussian and packet mixtures.",
        H("SmallQCSProfiles"),
        Blocks(
            Entry("thermalprofile-schwartz", "thermalProfile_schwartz", "Thermal Profile schwartz",
                "For positive s the centered Gaussian profile is Schwartz.", DescribeRole.Theorem),
            Entry("thermalpacketprofile", "thermalPacketProfile", "Thermal Packet Profile",
                "For k positive and t in [0,1], the real mixture has a centered thermal Gaussian of weight 1 − t/2 and k translated packet profiles of weight t/(2k) each.", DescribeRole.Definition),
            Entry("positiontranslatedkernel", "positionTranslatedKernel", "Position Translated Kernel",
                "A position translation by b replaces (x,y) by (x-b,y-b).", DescribeRole.Definition),
            Entry("thermalpacketkernel", "thermalPacketKernel", "Thermal Packet Kernel",
                "For k positive and t in [0,1], the affine sum has a centered thermal kernel of weight 1 − t/2 and k displaced pure kernels of weight t/(2k) each.", DescribeRole.Definition),
            Entry("wigner-thermalpacketkernel", "wigner_thermalPacketKernel", "Wigner thermal Packet Kernel",
                "The real profile of the explicit affine translated mixture equals the Wigner integral of that mixed position kernel pointwise.", DescribeRole.Theorem),
            Entry("thermal-packet-exact-profile", "thermal_packet_exact_profile", "Thermal packet exact profile",
                "For all real N at least one and all positive real E there is a finite translated thermal-packet kernel with a unit packet vector, exact Wigner absolute mass N, strictly positive Wigner squared integral, and sum of derivative squared integrals less than 2 E times that integral.", DescribeRole.Theorem))));

    private static DocumentBlock Entry(string id, string declaration, string title, string statement,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(statement))), role);
}
