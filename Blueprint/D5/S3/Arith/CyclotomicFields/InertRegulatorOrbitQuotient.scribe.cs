using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;
internal sealed class InertRegulatorOrbitQuotientDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Inert marked regulator orbit quotient", H("Exact orbit relation elimination and second augmentation"), Blocks(
            Describe.Lean(DescribeId.Create("actual-regulator-relation-iff"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/InertRegulatorOrbitQuotient.actual_regulator_relation_iff"),
                H("Actual orbit relations are the marked scalar and orbit augmentation"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In a scalar rotation module the literal orbit of the marked pair spans exactly the relations whose second coordinate is a scalar multiple of the marked coordinate and whose remaining first coordinate lies in the rotation-difference image of the marked orbit. The protected cyclic trace gives explicit witnesses for the orbit differences and their converse. No scalar invertibility is assumed here."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-maximal-regulator-quotient"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/InertRegulatorOrbitQuotient.actual_maximal_regulator_quotient"),
                H("Maximal marked-coordinate elimination and second augmentation obstruction"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a periodic marked orbit with a reversing involution, an invertible second marked coordinate yields an actual linear equivalence of the pair quotient with the orbit-augmentation quotient. Reflection preserves both relation lattices and the equivalence intertwines their representative actions. If the marked regulator is already an ambient rotation difference, the quotient relations lie in the second difference image. This is the scalar-module core of the inert maximal-layer regulator presentation. The actual global and local number-field unit lattice identification, arithmetic value of the marked coordinate, and Leopoldt defect interpretation remain separate written proofs."))), DescribeRole.Theorem))));
}
