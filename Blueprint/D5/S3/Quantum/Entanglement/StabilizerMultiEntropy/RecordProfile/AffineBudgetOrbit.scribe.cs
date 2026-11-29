using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.RecordProfile;
internal sealed class AffineBudgetOrbitDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A single affine orbit partition attains all branches simultaneously.", H("A single affine orbit partition attains all branches simultaneously"),
        Blocks(Describe.Lean(DescribeId.Create("affine-budget-attains"),
            DeclarationHandle.Create("D5/S3/Quantum/Entanglement/StabilizerMultiEntropy/RecordProfile/AffineBudgetOrbit.affine_budget_attains"),
            H("A single affine orbit partition attains all branches simultaneously"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("An affine map of order four carries one eight-point transversal through a partition of the five-dimensional binary space. Its relation counts yield equality in the eight-sign formula; taking the product with any residual complement preserves the normalized Walsh value in each branch."))),
            DescribeRole.Theorem))));
}
