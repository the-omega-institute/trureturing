using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.Wigner;

internal sealed class ThermalGaussianDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Analysis/Wigner/ThermalGaussian.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumStates/arnhem2026wignerqcs");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The centered thermal Gaussian kernel and its real-quadrature transform.",
        H("ThermalGaussian"),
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
                "For positive s the sum of squared directional-derivative integrals is 1/(pi s²).", DescribeRole.Theorem))));

    private static DocumentBlock Entry(string id, string declaration, string title, string statement,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(statement))), role);
}
