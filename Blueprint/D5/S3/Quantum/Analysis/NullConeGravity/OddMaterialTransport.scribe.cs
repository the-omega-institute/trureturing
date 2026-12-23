using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.NullConeGravity;

internal sealed class OddMaterialTransportDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The reduced curl equation has an exact square factor after substitution of the material readings.",
        H("The odd material transport identity"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("odd-material-transport"),
                DeclarationHandle.Create("D5/S3/Quantum/Analysis/NullConeGravity/OddMaterialTransport.odd_material_transport"),
                H("Cancel the square of the spatial symbol"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix a spatial covector and encode the coefficient derivatives at an epoch by real scalar jets. The two diagonal metric weights have logarithmic derivatives given by minus twice their directional expansion rates. The observation coefficient is normalized using the difference of those rates, and the shift coefficient obeys its first derivative relation.")),
                    Paragraph(Text("The first derivative of the product of the observation coefficient and the first symbol derivative equals the spatial symbol times a wave-vector-independent coefficient. Differentiating once more gives the product-rule expression for its second derivative. The vorticity remainder factors as the symbol squared times the product of the two expansion rates and the stated scalar coefficients.")),
                    Paragraph(Text("Together these identities make the full reduced curl residual equal the symbol squared times the primitive third-order strain residual, including the vorticity term. The statement checks the scalar jet algebra used in the marked LRS transport calculation."))),
                DescribeRole.Theorem)
        ), []));
}
