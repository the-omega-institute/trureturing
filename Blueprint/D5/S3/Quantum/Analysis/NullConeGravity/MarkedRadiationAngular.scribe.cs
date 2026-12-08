using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.NullConeGravity;

internal sealed class MarkedRadiationAngularDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A closed scalar momentum triangle reduces the geometric overlap and the second-trace weight.",
        H("The angular terms of the marked radiation scalar triad"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("marked-radiation-angular"),
                DeclarationHandle.Create("D5/S3/Quantum/Analysis/NullConeGravity/MarkedRadiationAngular.marked_radiation_angular"),
                H("Ordered angular overlap and trace multiplier"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Assume that all three closed momentum legs are nonzero. The temporal multipliers and the sound-square parameter are independent in the algebraic statement. The geometric part is the ordered sum of six terms with the scalar polarization overlap. Momentum closure and the cross-product identity make that sum one quarter of the squared area. The weighted trace part retains the linear sum of the three signed temporal multipliers in its symmetric polynomial.")),
                    Paragraph(Text("After clearing the denominators, the two contractions give the area and symmetric-multiplier symbol. If the three temporal magnitudes obey the triangle inequalities and have a positive common lower bound, the theorem also bounds the angular coefficient. Multiplying a triangle inequality by that lower bound controls a weighted square by the product of the three magnitudes. This estimate is used in the time-smoothed cubic; the lattice limit and graph domain require further analysis."))),
                DescribeRole.Theorem)
        ), []));
}
