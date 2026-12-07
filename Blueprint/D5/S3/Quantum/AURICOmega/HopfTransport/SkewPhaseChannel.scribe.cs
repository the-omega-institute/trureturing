using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.HopfTransport;

internal sealed class SkewPhaseChannelDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/AURICOmega/HopfTransport/SkewPhaseChannel.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A radial Bloch map with an axial skew has a sharp complete-positivity threshold.",
        H("Complete positivity for radial scaling with axial skew"),
        Blocks(
            Describe.Lean(DescribeId.Create("skew-map"), DeclarationHandle.Create(Prefix + "skewMap"),
                H("Axial-skew qubit map"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Take the qubit map whose unnormalized Choi matrix has corner diagonal (1+c)/2, "
                    + "corner off-diagonal c−wi and its conjugate, and two remaining diagonal values (1−c)/2."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("skew-map-spec"), DeclarationHandle.Create(Prefix + "skewMap_spec"),
                H("Sharp complete positivity, trace preservation and Bloch action"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For real c and w the map preserves trace and acts on the existing Bloch coordinates "
                    + "by (x,y,z) ↦ (cx−wy,wx+cy,cz). It is completely positive exactly when "
                    + "−1/3 ≤ c ≤ 1 and 4w² ≤ (1−c)(1+3c). The two middle coordinates give the upper "
                    + "bound c ≤ 1. In the corner block the two eigenvalues are "
                    + "(1+c)/2 ± √(c²+w²). The corner lower eigenvalue determines the quadratic boundary."))),
                DescribeRole.Theorem)),
        []));
}
