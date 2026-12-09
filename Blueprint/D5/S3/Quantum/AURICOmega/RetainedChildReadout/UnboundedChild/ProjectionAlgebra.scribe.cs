using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild;

internal sealed class ProjectionAlgebraDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Extending a symmetric family of projections",
        H("Extending a symmetric family of projections"),
        Blocks(Describe.Lean(
            DescribeId.Create("unbounded-child-projection-extension"),
            DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/ProjectionAlgebra.symmetric_extension"),
            H("Complement a stack of row isometries"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("The projections defined by the input row isometries sum to a scalar β times the identity with β greater than one. Their trace pairing has a common value for distinct indices. Complementing the column isometry of the normalized stack gives projections with the original rank, sum (1 − 1/β)⁻¹ times the identity, and a common trace pairing for distinct indices. The target dimension is the row dimension of the stack minus its column dimension."))),
            DescribeRole.Theorem))));
}
