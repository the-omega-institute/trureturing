using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Lorentz;

internal sealed class BivectorBoostDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exterior square of the axial Lorentz boost in oriented Weyl coordinates.",
        H("Euclidean amplification under the axial Lorentz boost"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("axial-lorentz-bivector-geometry"),
                DeclarationHandle.Create("D5/S3/Geometry/Lorentz/BivectorBoost.axialBivector_geometry"),
                H("The induced boost and its curvature norm"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The exterior square sends the wedge of two vectors to the wedge of their boosts. In the oriented pair basis, the boost mixes 01 with 31 and 02 with 23. It fixes 03 and 12. The sums and differences in the two coupled planes give a real orthonormal eigenbasis for every rapidity.")),
                    Paragraph(Text("The two nonconstant rates are the exponential of rapidity and its reciprocal, each occurring twice. The complexified action has Euclidean operator norm equal to the exponential of absolute rapidity. Pullback of a complex curvature matrix uses this operator on both sides. Applying the Euclidean bound to every column gives the Frobenius bound with twice the absolute rapidity.")),
                    Paragraph(Text("The radiation curvature estimate uses this bound to compare bivector components in the adapted and laboratory frames. [Pair creation and crossed scattering](https://github.com/the-omega-institute/trureturing-experiments/blob/67b4694197a610078c144732c80c49f224904ade/experiments/quantum-geometry/radiation-crossed-curvature/README.md)"))),
                DescribeRole.Theorem)
        ), []));
}
