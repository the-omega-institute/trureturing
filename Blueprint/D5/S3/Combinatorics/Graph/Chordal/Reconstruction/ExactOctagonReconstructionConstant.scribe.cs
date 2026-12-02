using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Chordal.Reconstruction;

internal sealed class ExactOctagonReconstructionConstantDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Chordal/Reconstruction/ExactOctagonReconstructionConstant";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The regular octagon has exact chordal reconstruction coefficient (1 + √2)/2. Every fixed finite chordal graph has a smaller coefficient.",
        H("Exact chordal reconstruction in the regular octagon"),
        Blocks(
            Result("upper", "octagon_chordal_reconstruction_le_lambda", "Universal residual bound",
                "Apply scalar chordal reconstruction to each of the four unsigned facet evaluations. Synthesize the four potentials with half the sum of the corresponding normal vectors. The frame identity recovers the original edge gain, and each facet of the synthesized residual is bounded by half the absolute row sum, (1 + √2)/2."),
            Result("lower", "octagon_chordal_reconstruction_gt_sub_eps", "Finite witnesses below the constant",
                "The old vertices are the leaves of a full binary tree and form a clique. A fresh vertex sees its parent and old descendants. Reverse insertion gives the elimination order.",
                "Use the lexicographic first split to assign old gains. For each triangle whose gains do not cancel, at most three bits determine the local row. Above height three the rows are affine in a power of 1 − √2. Checking the endpoints at heights four and five bounds all subsequent rows.",
                "Split the incoming normal at every fresh vertex into the normals turned by 90 and −45 degrees, with weights one and √2. Every carrying edge except the root input has pairing equal to (1 + √2)/2 times its mass. The total mass grows geometrically and the root deficit stays bounded.",
                "Copy the template on every coordinate line of one word clique. Averaging the line pairings leaves a term from the old divergences. Subtract one fixed core potential before pairing, since the old divergences sum to zero. The core edge cap bounds those potential differences by the candidate residual cap plus one. The centered word moment estimate then bounds the remaining term by that factor times the flow mass times the square root of ((Q − 1)/L), where Q is the old clique size and L is the word length. The correction tends to zero as the word length grows."),
            Result("coefficient", "octagon_chordal_reconstruction_sup_eq_lambda", "Exact universal coefficient",
                "The coefficient is the supremum of zero and the strict finite obstruction thresholds. The universal potential bound bounds every threshold above, and the finite witnesses approach the same value from below."),
            Result("pinned-gap", "octagon_pinned_flow_ratio_le_sub_gap", "Quantitative pinned flow gap",
                "Decompose each edge functional into signed normals with total mass equal to its dual norm. Rescale the diagonal normals to integer vectors and write A and D for the axial and diagonal coefficient sums. Two square residual bounds give a pairing deficit of at least (√2 − 1)|A − √2 D|/2.",
                "A nonnegative balanced kernel vector decomposes into vectors of minimal support. Each such vector has an integer representative from maximal minors, and Hadamard bounds the minors. The nonzero integer A² − 2D² then bounds the deficit relative to mass by (√2 − 1)/(4K² 4^(K−1)) for K = 2F + 1, where F counts the fresh vertices."),
            Result("finite-gap", "octagon_finite_chordal_strict_lt_lambda", "Strict finite-graph bound",
                "Finite-dimensional separation yields one potential for each gain, with a residual cap below (1 + √2)/2 by an explicit positive amount depending only on the number of vertices. The same cap applies to every unit-curl skew gain on the graph."))));

    private static DocumentBlock.Describe Result(string id, string declaration, string heading,
        params string[] paragraphs) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + declaration),
            H(heading), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(paragraphs.Select(text => Paragraph(Text(text))).ToArray()), DescribeRole.Theorem);
}
