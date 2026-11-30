using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.GibbsOverlap;

internal sealed class MarginalMatchedGibbsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Recovery/GibbsOverlap/MarginalMatchedGibbs.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact finite conditional entropy minimum and ordinary Petz return at a matched marginal.",
        H("Marginal-matched Gibbs states and ordinary Petz recovery"),
        Blocks(
            Paragraph(Text(
                "The two classical flags belong to the traced-out system. The retained matrices may " +
                "be noncommuting. The construction takes a Hermitian field satisfying the exact " +
                "marginal equation as input. Existence of a field for a prescribed family of " +
                "marginals, and an instance with strict fidelity separation, are separate results.")),
            Entry("reference-blocks", "referenceBlocks", "Reference flag blocks",
                "The rare block is tS and the common block is Q − tS.", DescribeRole.Definition),
            Entry("gibbs-blocks", "gibbsBlocks", "Gibbs flag blocks",
                "The rare and common blocks are t exp(log S + H) and exp(log(Q − tS) + H).",
                DescribeRole.Definition),
            Entry("matching-data", "MatchingData", "Exact marginal matching data",
                "Take faithful retained densities P and Q, positive definite S and Q − tS, positive " +
                "t, and a Hermitian H for which the two Gibbs blocks sum to P.",
                DescribeRole.Definition),
            Entry("reference-state", "referenceState", "Physical reference density",
                "Assemble the two reference blocks in the joint retained and flag space.",
                DescribeRole.Definition),
            Entry("gibbs-state", "gibbsState", "Physical matched Gibbs density",
                "Assemble the two Gibbs blocks in the same joint space. The matching equation " +
                "and the normalization of P give trace one.", DescribeRole.Definition),
            Entry("retained-state", "retainedState", "Retained density",
                "Take the right partial trace of the joint density.", DescribeRole.Definition),
            Entry("entropy-loss", "entropyLoss", "Physical conditional entropy loss",
                "Subtract the finite trace-log relative entropy of the retained densities from " +
                "the corresponding joint quantity.", DescribeRole.Definition),
            Entry("matched-states", "faithful_matched_states", "Faithful joint states with exact marginals",
                "The reference and Gibbs joint densities are positive definite. Their retained " +
                "partial traces are Q and P, respectively."),
            Entry("stationarity", "log_stationarity", "One additive field on both flags",
                "The logarithm of the Gibbs joint matrix equals the logarithm of the reference " +
                "plus H tensored with the flag identity."),
            Entry("loss-identity", "entropy_loss_identity", "Exact entropy decomposition on the marginal constraint",
                "For any joint density of retained marginal P, the loss is its relative entropy " +
                "to the Gibbs density plus Re Tr(P(H − (log P − log Q))). The identity also " +
                "holds in additive form for support-aware relative entropy, with all three " +
                "terms finite. The trial can be singular or have coherence across flags."),
            Entry("minimum-value", "minimum_value", "The value at the Gibbs density",
                "The Gibbs density attains the marginal pressure Re Tr(P(H − (log P − log Q)))."),
            Entry("exact-minimum", "exact_marginal_minimum", "The Gibbs density uniquely minimizes the loss",
                "For every feasible trial, the loss gap is its finite relative entropy to the " +
                "Gibbs density and is at least half the squared Hilbert–Schmidt norm of the " +
                "matrix difference. Equality of the losses holds exactly at the Gibbs density."),
            Entry("rare-recovery", "rareRecovery", "Recovered block coefficient",
                "With K = Q raised to the power −1/2, sandwich KPK between the square roots of S.",
                DescribeRole.Definition),
            Entry("recovery-blocks", "recoveryBlocks", "Ordinary Petz flag blocks",
                "The rare block is t times the recovered coefficient for S. The common block is " +
                "the same sandwich with Q − tS in place of S.", DescribeRole.Definition),
            Entry("physical-petz", "ordinary_petz_eq_blocks", "Actual ordinary Petz on the Gibbs marginal",
                "Ordinary partial-trace Petz for the physical reference, evaluated on the true " +
                "Gibbs marginal, equals the joint matrix of the two recovered blocks."),
            Entry("petz-density", "ordinary_petz_faithful_density", "The physical Petz return is faithful and trace one",
                "Congruence gives positive definite blocks. Their traces combine to Tr(P) " +
                "using KQK = I."),
            Entry("rare-weights", "physical_rare_flag_weights", "Exact rare environment populations",
                "The rare environment probabilities of ordinary Petz and the Gibbs state are tr " +
                "and tg, with r = Re Tr(PKSK) and g = Re Tr(exp(log S + H)). Their difference " +
                "is t(r − g)."),
            Entry("fidelity-blocks", "physical_fidelity_blocks", "Root fidelity of the two physical flag blocks",
                "Root fidelity between the matched Gibbs state and the ordinary Petz return is " +
                "the sum of the two aligned block root fidelities."),
            Entry("finite-fidelity-deficit", "finite_fidelity_deficit_iff", "Criterion for strict fidelity separation",
                "For b equal to the attained constrained loss and any real c, physical root " +
                "fidelity is below exp(−cb/2) exactly when the sum of the block trace deficits " +
                "exceeds 2(1 − exp(−cb/2)). Each block deficit is the sum of its two traces " +
                "minus twice its root fidelity."),
            Entry("finite-fidelity-coefficient", "finite_fidelity_coefficient_iff",
                "Exact rare coefficient and common-block deficit",
                "In the finite separation criterion, the rare contribution equals " +
                "t[Re Tr(W) + Re Tr(Y) − 2F_root(W,Y)], where W = exp(log S + H) and Y is the rare " +
                "Petz coefficient. The common-block deficit enters at its actual finite value."))));

    private static DocumentBlock Entry(
        string id, string selector, string title, string explanation,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + selector),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), role);
}
