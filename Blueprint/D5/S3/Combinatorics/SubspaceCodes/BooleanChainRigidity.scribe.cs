using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SubspaceCodes;

internal sealed class BooleanChainRigidityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Boolean chain rigidity and weighted Walsh equality",
        H("Boolean chain rigidity and weighted Walsh equality"), Blocks(
            Describe.Lean(DescribeId.Create("boolean-chain-exact-hit-count"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SubspaceCodes/BooleanChainRigidity.exact_hit_count"),
                H("The factorially cleared Lubell sum literally counts the chains hit"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An exact fiber equivalence splits a permutation into its two labeled blocks. Fibers over an antichain are disjoint. Adjacent swaps of positions change just one eligible prefix, which forces all selected ranks to agree when every chain is hit."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("weighted-walsh-inverse-plateau"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SubspaceCodes/BooleanChainRigidity.weightedWalsh_inverse_plateau"),
                H("A saturated weighted Walsh response comes from one full plateau rank"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual unequal-weight shifted readout and independent deletion term reach their parity cap only if their active support is a complete maximizing rank and every residual argument on the rank lies in the closed plateau. No equal-weight assumption is used."))), DescribeRole.Theorem))));
}
