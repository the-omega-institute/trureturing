using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes;

internal sealed class WordTransferDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/WordTransfer.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/jiangyangzhong2026blockpolytopes");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The ordered product counts path dilates and its trace counts labeled cycle dilates.",
        H("Transfer counts for arbitrary capacity words"),
        Blocks(
            Node("transfer", "Capacity-indexed transfer", "heightTransfer", DescribeRole.Definition,
                "Index rows and columns by the common bounded heights. The entry at row r and column s is the stars-and-bars weight of height s when r+s is within the integer threshold, and zero otherwise. The initial vector is the multiplicity of the starting height."),
            Node("path", "Path lattice-point count", "card_path_dilate", DescribeRole.Theorem,
                "For a path with at least two blocks, multiply the initial row vector by the capacity matrices in edge order and sum the final row entries. A first-height weight and one destination-height weight per edge contribute exactly one weight per block."),
            Node("cycle", "Labeled cycle lattice-point count", "card_cycle_dilate", DescribeRole.Theorem,
                "For a cycle with at least three blocks, take the trace of the ordered product including the closing edge. The closing edge contributes the weight of the first block, so all block weights occur once."),
            Paragraph(Text(
                "For the length series, fix a positive block size a, a nonnegative integer dilation q, and one height bound H for all the floored thresholds floor(q b) of the positive capacities b. Use the state set Fin (H + 1) and regard the transition matrices and initial weights as rational. For any matrix B on these states, FiniteTransferSeries.walks_resolvent gives the shifted series whose coefficient at k+1 is u Bᵏ v for row u and column v. Cancel the common factor x from its polynomial identity to obtain the unshifted series with denominator det(I−xB), which has constant coefficient one. The same denominator works for finite sums of these observations, including the trace, which sums observations with matching coordinate rows and columns.")),
            Paragraph(Text(
                "For a fixed-phase period of p>0 thresholds, let M be its ordered product and Pᵣ the product of its first r transitions, with P₀=I. For 0≤r<p, wordProduct_append and the repeated list product give MᵏPᵣ at d=kp+r edges. Apply the resolvent with B=M and right columns Pᵣv. Substitute x=yᵖ and multiply by yʳ. At d=kp+r the coefficient is the initial-weight row times MᵏPᵣ times the all-ones column for paths, or the trace of MᵏPᵣ for labeled cycles. Coefficients outside the residue are zero. Delete degrees below one for paths and three for cycles by subtracting the corresponding truncation polynomial. Both resulting series have common denominator det(I−yᵖM). The cycle closes the fixed-phase prefix, including its tail when r>0.")),
            Paragraph(Text(
                "For a finite labeled alphabet ι with threshold map c, set A to the sum of Tₗ=heightTransfer a H (c l). The baseline private theorem CQReplicaRegroupingSupplier.sum_pow_words in D5/S3/Quantum/Information/MultiEntropy/CQReplicaCoarseGraining.lean uses alphabet type ι with classical decidable equality, the natural square matrix semiring on Fin (H + 1), map l ↦ Tₗ, and exponent d. List.map_ofFn identifies its ordered summand for w : Fin d → ι with wordProduct a H (List.ofFn (c ∘ w)), so Aᵈ sums the products over all labeled words, including distinct letters with equal thresholds.")),
            Paragraph(Text(
                "Cast that identity to rational matrices and apply the resolvent with B=A and x=y. The path observation of Aᵈ sums path counts over all words of d edges. The trace of Aᵈ sums labeled-cycle counts over the same words. Subtract the short-length truncation in each case. The denominator det(I−yA) works for both series and for any finite family of rational row-column observations with a nonnegative length cutoff. Subtracting a truncation polynomial subtracts the denominator times that polynomial from the numerator. These denominators may admit cancellation."))),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/HeightFibers")),
         DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Kozlov/TransferCount")),
         DocumentEdge.Dependency.Create(GidRef.Create("D5/S1/Recurrence/FiniteTransferSeries"))]));

    private static DocumentBlock Node(string id, string title, string name, DescribeRole role, string prose) =>
        Describe.Lean(DescribeId.Create("adjacent-block-wordtransfer-" + id),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), role);
}
