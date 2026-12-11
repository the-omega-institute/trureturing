using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;
internal sealed class ReflectionNormRowDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Reflection norm determinant supplies the wild row",
        H("Reflection norm determinant supplies the wild row"), Blocks(
            Describe.Lean(DescribeId.Create("reflection-norm-residue-collapse"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/ReflectionNormRow.residueNorm_eq"),
                H("Product of the equal residue conjugates is the original residue"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The literal finite product is reduced to the explicit Fermat Frobenius input over the residue prime field."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("reflection-norm-scaled-rank-test"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/ReflectionNormRow.scaled_pair_minor"),
                H("One common calibration preserves the two-row decision"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Written arithmetic attachment: at the unique totally ramified prime of the degree-p reflection field, the global norm is its local multiplication determinant. For a norm-one unit write u minus one as a uniformizer times z. Divide the determinant by p, then reduce: the result is the common nonzero uniformizer factor times the residue of z. Only multiplication modulo p squared is needed. This attachment and the class arithmetic are not formalized here."))), DescribeRole.Theorem))));
}
