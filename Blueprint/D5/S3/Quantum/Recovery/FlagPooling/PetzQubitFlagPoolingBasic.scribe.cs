using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.FlagPooling;

internal sealed class PetzQubitFlagPoolingBasicDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Recovery/FlagPooling/PetzQubitFlagPoolingBasic.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For a finite group of classical flags carrying positive semidefinite qubit blocks, " +
        "a Bloch covariance determines the difference between recomputed and pooled ordinary Petz recovery.",
        H("Actual ordinary Petz recovery under qubit flag pooling"),
        Blocks(
            Paragraph(Text(
                "Take a reference that is block diagonal in a finite classical flag basis, with " +
                "positive semidefinite 2 × 2 reference blocks Sⱼ. A deterministic grouping sums " +
                "the reference blocks within each group and preserves the retained input and reference " +
                "marginals P and Q. For P supported on Q, use M = Q⁻¹ᐟ² P Q⁻¹ᐟ², with the inverse square " +
                "root taken on the positive spectrum and extended by zero on the kernel. The same M " +
                "enters both recoveries. The Lean statements work within one group and take the " +
                "Hermitian matrix M directly.")),
            Paragraph(Text(
                "Write Sⱼ = (wⱼI + vⱼ · σ)/2 in unscaled Pauli matrices, with wⱼ the trace. " +
                "Set S = ∑ⱼ Sⱼ, w = ∑ⱼ wⱼ, v = ∑ⱼ vⱼ, dⱼ = wⱼ + √(wⱼ² − ‖vⱼ‖²), " +
                "D = ∑ⱼ dⱼ, and d = w + √(w² − ‖v‖²). A nonzero singular block has positive " +
                "trace and positive denominator. A zero block has zero square root and contributes " +
                "zero to all weighted sums, using Lean's zero reciprocal convention. If w = 0, " +
                "every block in the group is zero and the recovery defect vanishes.")),
            Describe.Lean(
                DescribeId.Create("petz-qubit-flag-pooling-actual"),
                DeclarationHandle.Create(Module + "actual_pooling"),
                H("Exact defect of recomputed recovery"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The recomputed block is √S M √S. Pooling the original recovery gives " +
                        "∑ⱼ √Sⱼ M √Sⱼ. Both use the actual positive square roots. For any Hermitian " +
                        "M = m₀I + m · σ, their difference Δ, in that order, is (Hm) · σ/2. " +
                        "Here m is half the Bloch vector of M, C = ∑ⱼ vⱼvⱼᵀ/dⱼ − vvᵀ/d, " +
                        "and H = (Tr C)I₃ − C.")),
                    Paragraph(Text(
                        "The scalar likelihood term contributes m₀S to both blocks, and the trace " +
                        "terms from m · σ add across the group. The defect is therefore traceless. " +
                        "Its remaining Pauli coefficients come from applying H to the likelihood " +
                        "direction. The trace of C equals d − D."))),
                DescribeRole.Theorem),
            Paragraph(
                Text("The full trace norm is ‖Δ‖₁ = ‖Hm‖, and its pairing with the common " +
                    "likelihood is Tr(MΔ) = mᵀHm. "),
                Ref(Module + "actual_pooling_traceNorm"), Text(" "),
                Ref(Module + "actual_pooling_pairing")),
            Describe.Lean(
                DescribeId.Create("petz-qubit-flag-pooling-denominator-gap"),
                DeclarationHandle.Create(Module + "denom_gap_ge_variance"),
                H("The denominator gap bounds normalized Bloch variance"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The pooled denominator satisfies d − D ≥ ½ ∑ⱼ wⱼ ‖vⱼ/wⱼ − v/w‖². " +
                    "The variance uses trace weights and the normalized Bloch vectors. Zero-weight " +
                    "terms vanish, including the case of a zero-weight group. The proof compares the " +
                    "weighted variance of the unit-hemisphere coordinates with the gap between the " +
                    "pooled radial coordinate and the sum of the individual radial coordinates."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("petz-qubit-flag-pooling-covariance-decomposition"),
                DeclarationHandle.Create(Module + "covariance_decomposition"),
                H("Centered covariance and the pooled-denominator correction"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For positive total trace, D and d are positive. Set aⱼ = vⱼ/dⱼ − v/D. " +
                    "The matrix C equals ∑ⱼ dⱼ aⱼaⱼᵀ + ((d − D)/(Dd)) vvᵀ. The first term " +
                    "measures the spread of the denominator-normalized Bloch vectors around their " +
                    "weighted mean. The second accounts for the denominator of the recomputed " +
                    "square root. The gap inequality makes the correction nonnegative, so C is " +
                    "positive semidefinite, as is its complement H = (Tr C)I₃ − C."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "The source is the groupwise Pauli derivation in §15.1 of Ordinary Petz recovery " +
                "under marginal-preserving noise and boundary testing. The matched statistical " +
                "result and arbitrary coherent environments lie outside these declarations.")))));
}
