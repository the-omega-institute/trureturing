using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Lorentz;

internal sealed class TimelikeRicciDesign4DDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sixteen fixed rational timelike pairs determine the Ricci contraction of an algebraic curvature tensor.",
        H("Ricci curvature from sixteen timelike sectional coefficients"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("sixteen-timelike-ricci-design"),
                DeclarationHandle.Create("D5/S3/Geometry/Lorentz/TimelikeRicciDesign4D.sixteen_timelike_ricci_design"),
                H("A finite rational design for Ricci curvature"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("In the marked four-dimensional Minkowski frame, both rational directions of every pair and their forward difference are future timelike. The observation at each pair is the sectional coefficient evaluated on its oriented bivector. If two real algebraic curvature tensors have equal profiles on these sixteen pairs, their Ricci contractions agree.")),
                    Paragraph(Text("The integer measurement matrix has a square minor with a left inverse modulo nineteen. Four integral vectors belong to its measurement kernel and have zero Ricci contraction. Their independent coordinates outside the minor let one subtract a linear combination so the invertible minor controls all the remaining coordinates."))),
                DescribeRole.Theorem)
        ), []));
}
