using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.NormalSubgroupOrders;

internal sealed class SufficiencyDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The prescribed order follows from its arithmetic witness.",
        H("Construction from a Prime Witness"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("sufficiency-of-prime-witness"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/NormalSubgroupOrders/Sufficiency.sufficiency_of_prime_witness"),
                H("Construction at the prescribed order"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The witness specifies the least positive residue exponent and the exact p-part, q-part, and coprime remainder. It supplies the irreducible action and hence an actual noncyclic finite group with property D at the specified order."))),
                DescribeRole.Theorem))));
}
