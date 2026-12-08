using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.Repetition;

internal sealed class OddInverseDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Recovery/Repetition/OddInverse.";
    private static AssessedProvenance PriorArt => AssessedProvenance.FromRepo(
        LibraryNoteRef.Create("D5/L/HilbertOperators/huang2019coherenterrors"),
        LibraryNoteRef.Create("D5/L/HilbertOperators/iverson2020logicalcoherence"),
        LibraryNoteRef.Create("D5/L/Observer/wagner2022syndromemoments"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For n = 2r+1 ≥ 3, apply independent local rotations exp(−iθⱼX/2) with θⱼ ∈ [−π/2,π/2], then measure adjacent parities and correct the minimum-weight representative. Put b = choose(2r,r)/2^(2r).",
        H("Odd repetition syndrome-to-channel inverse"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("positive-triangle-channel-iff"),
                DeclarationHandle.Create(Module + "positive_triangle_channel_iff"),
                H("Reconstruction from a positive triangle"),
                StatementSource.WithoutFormula(), PriorArt,
                Blocks(Paragraph(Text(
                    "Fix a positive triangle i,j,k. Set xᵢ = √(mᵢⱼmᵢₖ/mⱼₖ) and xₗ = mᵢₗ/xᵢ for l ≠ i. "
                    + "Every xₗ must lie in [0,1] and every distinct product must match its labelled observation, "
                    + "including zeros. The majority expectation fixes τ. Choosing either sign at one site "
                    + "realizes κ = ±(b/2) ∏ √(1 − xⱼ²), with one value when the product vanishes."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("sparse-channel-iff"),
                DeclarationHandle.Create(Module + "sparse_channel_iff"),
                H("Exact sparse compatibility arc"),
                StatementSource.WithoutFormula(), PriorArt,
                Blocks(
                    Paragraph(Text(
                        "Suppose every off-diagonal moment is zero except one unordered pair with value a in both orientations. The exact conditions are "
                        + "0 ≤ a ≤ 1, 2b√a ≤ τ ≤ b(1+a), and τ² + 4κ² = b²(1+a)². "
                        + "The same conditions at a = 0 apply to all-zero pair data.")),
                    Paragraph(Text(
                        "With at most two biased sites the difference between complementary masses "
                        + "keeps only linear terms. For either site the signed count of the low-weight "
                        + "representatives telescopes to choose(2r,r), giving τ = b(u+v). "
                        + "Dividing both odd-length channel coordinates by 2b gives the three-site singular fiber. "
                        + "The two biases are the roots of z² − (τ/b)z + a, and either coherent sign is attained."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("syndrome-channel-iff"),
                DeclarationHandle.Create(Module + "syndrome_channel_iff"),
                H("Joint attainment with a full syndrome law"),
                StatementSource.WithoutFormula(), PriorArt,
                Blocks(
                    Paragraph(Text(
                        "The full law and the unconditional map ρ ↦ (1+τ)ρ/2 + (1−τ)XρX/2 + iκ(Xρ−ρX), on every complex 2×2 matrix, are jointly attained exactly when the law passes the even-character test and the coordinates pass one pair-data case. "
                        + "The positive edges of any attainable pair array form the clique on the positive biases, "
                        + "so multiple positive edges without a positive triangle are impossible.")),
                    Paragraph(Text(
                        "The same angles realize both observations. Their magnitudes come from arccos of the "
                        + "reconstructed or sparse biases, and the sign of one angle chooses the coherence. "
                        + "The real 00 entry and imaginary 10 entry of the output on |0⟩⟨0| identify τ and κ. "
                        + "The forward coherent coefficients and binary or Pauli moment identification are prior work. "
                        + "This inverse gives the exact attainable signed channel set at all boundaries."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("uniform-channel-iff"),
                DeclarationHandle.Create(Module + "uniform_channel_iff"),
                H("Logical channels at uniform syndrome probabilities"),
                StatementSource.WithoutFormula(), PriorArt,
                Blocks(Paragraph(Text(
                    "Uniform syndrome probabilities admit the entire a = 0 arc, including the three distinct "
                    + "channels (0,−b/2), (0,b/2) and (b,0). At five sites, b = 3/8. The arc has endpoints (0,±3/16) "
                    + "and passes through (3/8,0) at maximum τ."))),
                DescribeRole.Theorem))));
}
