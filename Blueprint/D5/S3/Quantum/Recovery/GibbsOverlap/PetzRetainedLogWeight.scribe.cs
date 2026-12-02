using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.GibbsOverlap;

internal sealed class PetzRetainedLogWeightDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Recovery/GibbsOverlap/PetzRetainedLogWeight.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sharp retained-spectrum comparison for the matrix logarithmic derivative and ordinary Petz recovery.",
        H("Sharp retained-spectrum log derivative coefficient"),
        Blocks(
            Paragraph(Text(
                "Fix a positive definite retained reference Q. In an eigenbasis of Q, the derivative " +
                "of the matrix logarithm multiplies each entry by the logarithmic divided difference. " +
                "When the two eigenvalues coincide the multiplier is their reciprocal. Multiplying " +
                "by the two square roots gives the normalized logistic Gram kernel. Its entries on " +
                "coincident eigenvalues are one, including between different vectors in the same eigenspace.")),
            Entry("slopes", "slopes", "Distinct retained log eigenvalues",
                "Take the set of logarithms of the eigenvalues of Q.", DescribeRole.Definition),
            Entry("gram", "distinctGram", "Logarithmic divided-difference Gram matrix",
                "Label the entries by distinct log eigenvalues. For distinct positive levels p and q, " +
                "the entry is √p √q (log p − log q)/(p − q). Each diagonal entry is one.",
                DescribeRole.Definition),
            Entry("coefficient", "optimalConstant", "Inverse-Gram coefficient",
                "Take the real part of the sum of the entries of the inverse Gram applied to the " +
                "vector of ones.", DescribeRole.Definition),
            Entry("dimension-order", "inverseSqrt_congruence_le_distinct_slopes",
                "Matrix comparison at the number of distinct levels",
                "For every complex positive semidefinite Z, Q⁻¹ᐟ² Z Q⁻¹ᐟ² is bounded in Loewner order " +
                "by m times D log_Q[Z], where m is the number of distinct eigenvalues. In the " +
                "eigenbasis, the difference is a Schur product of two positive semidefinite matrices."),
            Entry("optimal-order", "inverseSqrt_congruence_le_optimal", "Sharp matrix comparison",
                "On a nonempty retained space, c(Q) times D log_Q[Z] dominates Q⁻¹ᐟ² Z Q⁻¹ᐟ² " +
                "for every positive semidefinite Z. The distinct-level Gram is positive definite " +
                "by linear independence of the exponentials at distinct log eigenvalues. Its inverse " +
                "applied to the vector of ones gives the quadratic-form bound, which pulls back " +
                "to the original labels with multiplicities."),
            Entry("optimal-mass", "rareMass_le_optimal", "Sharp rare-mass comparison",
                "On a nonempty retained space, taking the trace against any positive semidefinite P " +
                "gives Re Tr(Y) ≤ c(Q) Re Tr(P D log_Q[Z]) for the ordinary Petz rare block coefficient Y."),
            Entry("attainment", "rank_one_attains_optimal", "Ambient rank-one attainment",
                "Choose one eigenvector per distinct retained level. On those coordinates take the " +
                "square root of the level for the rare input vector and the inverse-Gram solution " +
                "for the target vector. For the two resulting outer products the derivative trace " +
                "pairing is c(Q) and the recovered rare block has trace c(Q)²."),
            Entry("least-mass", "optimalConstant_isLeast", "Least coefficient for rare mass",
                "On a nonempty retained space, c(Q) is the least real coefficient valid for every " +
                "complex positive semidefinite target and rare input."),
            Entry("least-order", "optimalConstant_isLeast_order", "Least coefficient for matrix order",
                "On a nonempty retained space, c(Q) is the least real coefficient valid in the Loewner " +
                "inequality for every complex positive semidefinite rare input."),
            Entry("bounds", "optimalConstant_bounds", "Bounds for the sharp coefficient",
                "On a nonempty retained space, the coefficient lies between one and the number of " +
                "distinct eigenvalues. The lower bound follows from a diagonal entry and the upper " +
                "bound follows from the logistic Gram estimate and leastness."),
            Entry("physical-rare-flag", "physical_rare_flag_le_optimal", "Physical rare-flag probability",
                "For exact marginal matching data on a nonempty retained space, the rare flag of " +
                "ordinary partial-trace Petz applied to the actual Gibbs marginal has probability " +
                "at most t c(Q) Re Tr(P D log_Q[S]). The factor t is the same flag weight in the physical reference.")
        )));

    private static DocumentBlock Entry(
        string id, string selector, string title, string explanation,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + selector),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), role);
}
