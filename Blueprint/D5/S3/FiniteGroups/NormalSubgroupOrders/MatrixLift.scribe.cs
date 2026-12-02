using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.NormalSubgroupOrders;

internal sealed class MatrixLiftDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For distinct primes p and q and a positive ring exponent k, matrices of order q lift through reduction from ZMod(p^k) to ZMod(p).",
        H("Lifting Prime-Order Matrices"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("card-reduce-gl-kernel"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/NormalSubgroupOrders/MatrixLift.card_reduceGL_kernel"),
                H("Order of the reduction kernel"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Subtracting the identity identifies the kernel of matrix reduction with matrices over the additive scalar reduction kernel. Its order is a power of p."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("lift-prime-order"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/NormalSubgroupOrders/MatrixLift.lift_prime_order"),
                H("Lifting while preserving prime order"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Lift entries and use localness of reduction to reflect invertibility. The qth power lies in the reduction kernel. Raising the lift to the order of that kernel gives an element of order q, whose residue is an automorphism power with exponent coprime to q."))),
                DescribeRole.Theorem))));
}
