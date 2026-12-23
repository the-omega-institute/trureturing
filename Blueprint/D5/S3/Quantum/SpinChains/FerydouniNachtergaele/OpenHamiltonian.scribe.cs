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
            Blocks(
                Paragraph(Text(
                    "The ladder cross terms transfer one unit of magnetic weight between sites, conserving the total. "
                    + "The swap preserves the same sectors, and the singlet has support only at total weight zero. "
                    + "There the ladder connects the zero-zero basis vector to the two opposite-weight vectors, "
                    + "whose singlet coefficients have the opposite sign. The swap exchanges the two opposite-weight vectors. "
                    + "Combining these actions gives 6I − 4P₁ − 6P₀.")),
                Paragraph(Text("The two-site Casimir belongs to the tensor product of two spin-one spaces in magnetic order −1, 0, 1. Its eigenvalue-two space is exactly the fixed space of the antisymmetric projection, which is the total-spin-one summand."))),
            DescribeRole.Theorem))));
}
