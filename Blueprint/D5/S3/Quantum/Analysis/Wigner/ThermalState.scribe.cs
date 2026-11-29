using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.Wigner;

internal sealed class ThermalStateDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Analysis/Wigner/ThermalState.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumStates/arnhem2026wignerqcs");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Positive trace-one realization of the centered thermal Wigner kernel.",
        H("ThermalState"),
        Blocks(
            Entry("thermalfeature", "thermalFeature", "Thermal Feature",
                "The auxiliary Gaussian feature column at x is the normalized envelope at x multiplied by a packet at center sqrt(s-1/s) x.", DescribeRole.Definition),
            Entry("memlp-thermalfeature", "memLp_thermalFeature", "Mem Lp thermal Feature",
                "For positive s the feature kernel is square integrable.", DescribeRole.Theorem),
            Entry("thermalfeature-gram", "thermalFeature_gram", "Thermal Feature gram",
                "For s at least one the integral of the two feature columns is exactly the centered thermal kernel.", DescribeRole.Theorem),
            Entry("memlp-thermalkernel", "memLp_thermalKernel", "Mem Lp thermal Kernel",
                "For s at least one the centered thermal kernel belongs to L² on the product of the two position measures.", DescribeRole.Theorem),
            Entry("position-basis", "position_basis", "Position basis",
                "Complex Lebesgue L² on the real line admits a Hilbert basis over a countable index set.", DescribeRole.Theorem),
            Entry("thermal-state", "thermal_state", "Thermal state",
                "For s at least one the actual centered thermal integral operator is positive and trace class with trace one.", DescribeRole.Theorem))));

    private static DocumentBlock Entry(string id, string declaration, string title, string statement,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(statement))), role);
}
