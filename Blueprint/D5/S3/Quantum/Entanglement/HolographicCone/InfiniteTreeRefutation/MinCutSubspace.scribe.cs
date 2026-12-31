using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation;

internal sealed class MinCutSubspaceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The original C4 assertion about min-cut subspaces is refuted at every party number at least six.",
        H("MinCutSubspace"),
        Blocks(
            Paragraph(Text("An S-cell consists of all entropy vectors obtained by changing positive edge capacities on one fixed colored topological graph while preserving every minimizing cut for every boundary coalition, including all ties. Its min-cut subspace is the real linear span of this S-cell, exactly as in the original definition. Conjecture C4 asserts that every such subspace is also the min-cut subspace of a finite tree topology.")),
            Paragraph(Text("For any two assignments in the same S-cell, their edge capacities have common zeros, and their nonnegative cut slacks have common zeros. Finiteness supplies a single positive scalar c that simultaneously dominates every capacity and every cut slack of the second assignment by c times the first. Subtracting the second assignment from c times the first gives a nonnegative weighted graph in which each old minimizing cut remains minimizing. Its entropy vector is therefore exactly c times the first entropy vector minus the second.")),
            Paragraph(Text("If the first vector is a holographic extreme ray, the resulting decomposition forces every S-cell vector to lie on the same ray. Since the original vector itself belongs to its S-cell, the min-cut subspace is precisely its one-dimensional linear span. If a tree had the same subspace, a nonzero S-cell vector of that tree would be a strictly positive multiple of the original vector. Rescaling all tree weights would realize the forbidden vector, a contradiction. This excludes even acyclic positive support and hence implies the original positive tree-topology assertion is false.")))));
}
