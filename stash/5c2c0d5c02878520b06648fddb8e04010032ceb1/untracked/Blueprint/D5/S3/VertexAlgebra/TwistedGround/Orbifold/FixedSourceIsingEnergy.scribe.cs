using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.TwistedGround.Orbifold;

internal sealed class FixedSourceIsingEnergyDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/VertexAlgebra/TwistedGround/Orbifold/FixedSourceIsingEnergy.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Tensor energy of the odd twisted sector",
        H("Tensor energy of the odd twisted sector"),
        Blocks(
            Describe.Lean(DescribeId.Create("odd-stress-zero"),
                DeclarationHandle.Create(Prefix + "odd_stress_zero"),
                H("Odd stress zero mode"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("When the underlying fixed state is the lattice conformal vector, "
                    + "its mode of index one on the negative-parity slice agrees with the physical tensor L(0) "
                    + "on the underlying twisted vectors."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("odd-mode-energy-shift"),
                DeclarationHandle.Create(Prefix + "odd_mode_energy"),
                H("Energy shift of an odd axis mode"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The norm-four source has weight two. Corrected-field energy covariance "
                    + "at coefficient 2(−n−2) puts the image under L(n) of energy d in energy d − n. "
                    + "The statement uses unshifted tensor energy and allows any complex source parameter."))),
                DescribeRole.Theorem))));
}
