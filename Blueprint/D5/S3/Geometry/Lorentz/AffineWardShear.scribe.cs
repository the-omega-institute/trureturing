using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Lorentz;

internal sealed class AffineWardShearDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The compact stress symbol has a Ward correction under affine source time shear.",
        H("Ward conservation under affine time shear"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("affine-ward-shear"),
                DeclarationHandle.Create("D5/S3/Geometry/Lorentz/AffineWardShear.affine_ward"),
                H("Conserved stress reassembly and the sampled-stress obstruction"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("An affine time shear changes the spatial derivative at fixed laboratory time by subtracting the corresponding shear slope times the time derivative. Reassemble the symmetric stress from those changed spatial derivatives. The spatial divergence and trace both vanish as identities of the commuting derivative symbols.")),
                    Paragraph(Text("For the old stress symbol contracted with the changed derivatives, the universal zero-divergence law holds exactly at zero shear. The test symbols on the first and second spatial axes detect all three slope components.")),
                    Paragraph(Text("The continuum replay compares these two prescriptions at finite distance for a longitudinal affine shear. It includes the chain-rule coefficients, a nonzero sampled-stress residual, and source support in the causal future after a constant delay.")),
                    Paragraph(Text("Independent replay https://github.com/the-omega-institute/trureturing-experiments/pull/1800"))),
                DescribeRole.Theorem)), []));
}
