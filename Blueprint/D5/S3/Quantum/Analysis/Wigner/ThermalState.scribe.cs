using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.Wigner;

internal sealed class ThermalStateDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Analysis/Wigner/ThermalState.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ContinuousObservables/arnhem2026wignerqcs");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Centered thermal Wigner profiles and positive trace-one kernel realization.",
        H("ThermalState"),
        Blocks(
            Entry("thermalkernel", "thermalKernel", "Thermal Kernel",
                "The centered thermal kernel at (x,y) is exp(-((x+y)/2)²/s-s(x-y)²/4)/sqrt(pi s).", DescribeRole.Definition),
            Entry("thermalprofile", "thermalProfile", "Thermal Profile",
                "The real centered Gaussian at (q,p) is exp(-(q²+p²)/s)/(pi s).", DescribeRole.Definition),
            Entry("thermalkernel-wigner", "thermalKernel_wigner", "Thermal Kernel wigner",
                "For positive s the Wigner transform of the thermal kernel is its centered Gaussian profile.", DescribeRole.Theorem),
            Entry("thermalprofile-integrals", "thermalProfile_integrals", "Thermal Profile integrals",
                "For positive s the profile has signed and absolute mass one and squared integral 1/(2 pi s).", DescribeRole.Theorem),
            Entry("quadraturedirections", "quadratureDirections", "Quadrature Directions",
                "The two unit coordinate vectors (1,0) and (0,1) in the real phase plane.", DescribeRole.Definition),
            Entry("thermalprofile-gradient-integral", "thermalProfile_gradient_integral", "Thermal Profile gradient integral",
                "For positive s the sum of squared directional-derivative integrals is 1/(pi s²).", DescribeRole.Theorem),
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
