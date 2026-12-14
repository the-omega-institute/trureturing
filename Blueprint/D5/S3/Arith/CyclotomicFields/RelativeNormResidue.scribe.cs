using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;
internal sealed class RelativeNormResidueDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Graded arithmetic of the relative norm displacement",
        H("Graded arithmetic of the relative norm displacement"), Blocks(
            Describe.Lean(DescribeId.Create("golden-relative-norm-principal-unit-linear"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/RelativeNormResidue.principal_unit_linear"),
                H("Every positive power multiplies the linear graded term"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("This identity holds in the quotient by twice the initial ideal depth."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("golden-relative-norm-iterated-cube-residue"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/RelativeNormResidue.iterated_cube_residue"),
                H("Every successive cube adds the absolute ramification depth"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Once past the depth threshold, all iterated cubing errors vanish one step above the new leading grade. Applying this to an actual degree-three field step uses a separate initial norm-residue supplier."))), DescribeRole.Theorem))));
}
