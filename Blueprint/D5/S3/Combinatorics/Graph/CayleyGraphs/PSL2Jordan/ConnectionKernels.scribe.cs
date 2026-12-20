using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan;

internal sealed class ConnectionKernelsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ConnectionKernels.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Symmetries of the connection set", H("Symmetries of the connection set"),
        Blocks(
            Describe.Lean(DescribeId.Create("psl2-jordan-source-row-action-sum"),
                DeclarationHandle.Create(Prefix + "sourceRowActionSum"), H("Source-row action sum"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a group acting on a set, a finite set C of group elements, and a coefficient field K, the source-row operator maps f to the function whose value at x is the sum of f(g · x) over g in C."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("psl2-jordan-connection-rotate"),
                DeclarationHandle.Create(Prefix + "connection_rotate"), H("Rotation of the three families"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For an element h of a group, the rotation (g,k) ↦ (k⁻¹,k⁻¹g) preserves membership in the three-family connection set of h, including when the families coincide."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-actkernel-sourcerow-cycle"),
                DeclarationHandle.Create(Prefix + "actKernel_sourceRow_cycle"), H("Preservation of cyclic kernels"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a group acting on a set and a coefficient field, suppose the kernel is cyclic and diagonally invariant and the finite set of shifts is invariant under pair rotation. The source-row kernel sum is cyclic."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-actkernel-sourcerow-diagonalinvariant"),
                DeclarationHandle.Create(Prefix + "actKernel_sourceRow_diagonalInvariant"), H("Preservation of diagonal invariance"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a group acting on a set and a coefficient field, suppose the kernel is diagonally invariant and the finite set of shifts is invariant under simultaneous conjugation. The source-row kernel sum is diagonally invariant."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-triplepairing-actkernel-connection"),
                DeclarationHandle.Create(Prefix + "triplePairing_actKernel_connection"), H("Reduction to one translation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a group acting on a finite set and a coefficient field, suppose both kernels are cyclic and diagonally invariant. If C is the finset of all three-family connections of h, the pairing with the source-row kernel sum is |C| times the pairing shifted by (h,h⁻¹). Each distinct connection contributes once."))),
                DescribeRole.Theorem)),
        []));
}
