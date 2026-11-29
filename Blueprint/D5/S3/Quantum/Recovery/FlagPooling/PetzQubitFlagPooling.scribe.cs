using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.FlagPooling;

internal sealed class PetzQubitFlagPoolingDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Recovery/FlagPooling/PetzQubitFlagPooling.";
    private const string Basic = "D5/S3/Quantum/Recovery/FlagPooling/PetzQubitFlagPoolingBasic.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For a finite qubit flag group, exact pooling is equivalent to proportional blocks " +
        "or commutation with the likelihood, and the transverse covariance bounds the defect in trace norm.",
        H("Equality and trace-norm bounds for qubit flag pooling"),
        Blocks(
            Paragraph(
                Text("For positive semidefinite qubit reference blocks Sⱼ in one finite classical " +
                    "flag group, let Δ be the recomputed ordinary Petz block minus the sum of the " +
                    "original recovered blocks, at the common Hermitian likelihood M = m₀I + m · σ. " +
                    "With the Bloch covariance C and its complement H = (Tr C)I₃ − C, the defect " +
                    "is Δ = (Hm) · σ/2 by the actual pooling identity. "),
                Ref(Basic + "actual_pooling")),
            Describe.Lean(
                DescribeId.Create("petz-qubit-flag-pooling-exactness"),
                DeclarationHandle.Create(Module + "actual_pooling_zero_iff"),
                H("Exact pooling at a fixed likelihood"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The defect vanishes exactly when either every block is its trace fraction " +
                        "of the pooled block, or every block commutes with M. For positive total " +
                        "trace the first condition says that all nonzero blocks have the same " +
                        "normalized state. A zero-total-trace group consists entirely of zero " +
                        "blocks and satisfies the equality. When M is scalar, every block commutes " +
                        "with it and pooling is exact.")),
                    Paragraph(
                        Text("If the denominator gap vanishes, the normalized Bloch variance " +
                            "forces proportionality. If the gap is positive, zero defect forces " +
                            "the projections of the centered vectors and the pooled Bloch vector " +
                            "onto the plane perpendicular to m to vanish when m ≠ 0. The individual " +
                            "Bloch vectors are then parallel to m, which is the qubit commutation " +
                            "condition. These steps use the variance bound and covariance decomposition. "),
                        Ref(Basic + "denom_gap_ge_variance"), Text(" "),
                        Ref(Basic + "covariance_decomposition"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("petz-qubit-flag-pooling-trace-norm-bounds"),
                DeclarationHandle.Create(Module + "actual_pooling_norm_bounds"),
                H("Two-sided bounds from covariance perpendicular to the likelihood"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Assume m ≠ 0 and put n = ‖m‖, u = m/n, and c = Tr[(I₃ − uuᵀ)C] = uᵀHu. " +
                        "If d is the denominator of the pooled reference block and D the sum of " +
                        "individual denominators, the full trace norm satisfies " +
                        "n c ≤ ‖Δ‖₁ ≤ n √((d − D)c). For d > D, equivalently these estimates bound " +
                        "c between ‖Δ‖₁²/[n²(d − D)] and ‖Δ‖₁/n.")),
                    Paragraph(Text(
                        "The trace norm of the traceless qubit defect is ‖Hm‖. Cauchy–Schwarz " +
                        "gives the lower bound from uᵀHu, and H² ≤ (d − D)H in the positive " +
                        "semidefinite order gives the upper bound. Thus, at nonzero m, the " +
                        "covariance perpendicular to u detects exactly whether recomputing " +
                        "the recovery changes the pooled block."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "The equality cases and norm estimates follow the groupwise derivation in §15.1 " +
                "of Ordinary Petz recovery under marginal-preserving noise and boundary testing. " +
                "The matched statistical result and arbitrary coherent environments lie outside " +
                "these declarations.")))));
}
