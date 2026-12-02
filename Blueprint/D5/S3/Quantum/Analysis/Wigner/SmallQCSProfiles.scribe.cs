using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.Wigner;

internal sealed class SmallQCSProfilesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Analysis/Wigner/SmallQCSProfiles.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ContinuousObservables/arnhem2026wignerqcs");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact phase-space mass and vanishing gradient ratio for Gaussian and packet mixtures.",
        H("SmallQCSProfiles"),
        Blocks(
            Entry("thermalprofile-schwartz", "thermalProfile_schwartz", "Thermal Profile schwartz",
                "For positive s the centered Gaussian profile is Schwartz.", DescribeRole.Theorem),
            Entry("thermalpacketprofile", "thermalPacketProfile", "Thermal Packet Profile",
                "For real t, the centered thermal profile has coefficient 1 − t/2. Each of the k packet profiles translated in position by i times the spacing, for i from 1 to k, has coefficient t/(2k).", DescribeRole.Definition),
            Entry("positiontranslatedkernel", "positionTranslatedKernel", "Position Translated Kernel",
                "A position translation by b replaces (x,y) by (x-b,y-b).", DescribeRole.Definition),
            Entry("thermalpacketkernel", "thermalPacketKernel", "Thermal Packet Kernel",
                "For real t, the centered thermal kernel has coefficient 1 − t/2. Each of the k pure kernels translated in position by i times the spacing, for i from 1 to k, has coefficient t/(2k).", DescribeRole.Definition),
            Entry("thermal-packet-kernel-schwartz", "thermal_packet_kernel_schwartz", "Joint Schwartz regularity of the thermal-packet kernel",
                "Let k and m be arbitrary natural numbers and let the packet wavefunction be a finite sum of m Gaussian packets with real centers, scaled by a real number r. For every thermal width s > 0 and all real spacing d and affine parameter t, the resulting thermal-packet kernel agrees pointwise with a complex-valued Schwartz function of the two position variables.", DescribeRole.Theorem),
            Entry("wigner-thermalpacketkernel", "wigner_thermalPacketKernel", "Wigner thermal Packet Kernel",
                "For s > 0 and a finite packet superposition, the Wigner transform of the mixed position kernel equals its real thermal-packet profile at every phase-space point, for any real spacing and t.", DescribeRole.Theorem),
            Entry("thermal-packet-exact-profile", "thermal_packet_exact_profile", "Thermal packet exact profile",
                "For all real N at least one and all positive real E there is a finite translated thermal-packet kernel with s > 1, positive packet count and spacing, t in [0,1], a unit packet vector, exact Wigner absolute mass N, strictly positive Wigner squared integral, and sum of derivative squared integrals less than 2 E times that integral.", DescribeRole.Theorem))));

    private static DocumentBlock Entry(string id, string declaration, string title, string statement,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(statement))), role);
}
