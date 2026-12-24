using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Lorentz.Cosmology;

internal sealed class DynamicalScalarGateDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/Lorentz/Cosmology/DynamicalScalarGate";
    private const string Digest = "A dynamical scalar gate produces a fourth-order pointer and a seventh-order Hubble response.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Gid, Digest, "evidence-not-specified-by-formal-manifest"),
        H("A dynamical scalar gate in a homogeneous geometry"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("scalar-gate-leading-coefficients"),
                DeclarationHandle.Create(Gid + ".scalar_gate_leading_coefficients"),
                H("Formal coefficients of the pointer and Hubble rate"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Use rational formal Taylor streams for three homogeneous fields, "
                        + "their velocities, and the Hubble rate. The two coupled settings "
                        + "use signs plus and minus one, and the uncoupled setting uses "
                        + "zero. The initial pointer and pointer velocity vanish. The "
                        + "initial donor, switch velocity, and Hubble rate all equal one, "
                        + "while the switch and donor velocity initially vanish.")),
                    Paragraph(Text(
                        "The force comes from the sum of two squares divided by two. "
                        + "One square is the pointer, and the other is the donor minus "
                        + "the signed product of the squared switch and pointer. Include "
                        + "Hubble damping in all three velocity equations. The Hubble "
                        + "rate changes at minus three halves of the sum of squared "
                        + "velocities.")),
                    Paragraph(Text(
                        "The coefficient equations construct a full stream recursively. "
                        + "Each next coefficient depends only on the preceding coefficients, "
                        + "so the calculation through degree seven applies to every such "
                        + "stream. The pointer vanishes below degree four and its fourth "
                        + "coefficient is the sign divided by twelve. The Hubble coefficients "
                        + "match the zero-coupling stream below degree seven, with difference "
                        + "at degree seven equal to minus the squared sign divided by "
                        + "twenty-eight."))),
                DescribeRole.Theorem))));
}
