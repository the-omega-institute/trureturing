using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.SpinChains.FerydouniNachtergaele;

internal sealed class OpenHamiltonianDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The spin-one pair projector",
        H("The spin-one pair projector"),
        Blocks(Describe.Lean(
            DescribeId.Create("openhamiltonian-result"),
            DeclarationHandle.Create("D5/S3/Quantum/SpinChains/FerydouniNachtergaele/OpenHamiltonian.pairCasimir_two_iff"),
            H("The spin-one pair projector"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("The two-site Casimir belongs to the tensor product of two spin-one spaces in magnetic order −1, 0, 1. Its eigenvalue-two space is exactly the fixed space of the antisymmetric projection, which is the total-spin-one summand."))),
            DescribeRole.Theorem))));
}
