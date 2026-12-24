using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.FiniteRings;

internal sealed class AffineOppositeRecoveryDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Algebra/FiniteRings/AffineOppositeRecovery.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Determine exactly when observations recover both opposite compositions of coordinatewise affine maps.",
        H("Recovery of Opposite Coordinatewise Affine Compositions"),
        Blocks(
            Paragraph(Text("Let K be a field and I an arbitrary index type. Each factor is a family of scalar affine maps, which induces a self-map of the product K^I. Both factors can be constant, coincide, or be noninvertible. The ordered target is the forward and reverse compositions. Equality of the coordinate families is equality of the induced product maps: evaluate on constant input vectors to recover every scalar coordinate map.")),
            Entry("affine-recovery-family", "Family", "Coordinatewise affine family",
                "At each index choose an affine self-map of the scalar line."),
            Entry("affine-recovery-factors", "Factors", "Ordered factors",
                "An ordered pair of such coordinate families, with no additional restriction."),
            Entry("affine-recovery-evaluate", "evaluate", "Point evaluation",
                "Apply the coordinate map to the corresponding input coordinate, returning the entire vector."),
            Entry("affine-recovery-target", "target", "The two compositions",
                "The target consists of the coordinatewise forward composition B after A, followed by the reverse composition A after B. The scalar compositions at each index have the same multiplier by the simultaneous affine composition compatibility theorem."),
            Entry("affine-recovery-fixed-read", "fixedRead", "Fixed observation sets",
                "For a set S of forward evaluation points and a set T of reverse evaluation points, record all forward responses indexed by S and all reverse responses indexed by T."),
            Entry("affine-recovery-covers", "Covers", "Coordinate coverage",
                "Both S and T are nonempty. For every coordinate there are two points in S differing on that coordinate, or there are two points in T differing on it. The choice of order may vary with the coordinate."),
            Theorem("affine-recovery-fixed-iff", "fixed_recovery_iff", "Exact recovery from arbitrary fixed sets",
                "A deterministic recovery function defined on the entire record type exists if and only if the coordinate index type is empty or the two sets satisfy coordinate coverage. S and T need not be finite.",
                "If two factor pairs have the same record, the two observed values at a varying coordinate identify the common multiplier there. A value from each of the nonempty sets then determines each translation, so the recovery criterion applies. If one set is empty, two pairs of constant maps can agree on the observed order and differ on the other. If neither set varies on some coordinate, compare the identity pair with a pair writing the two observed constants on that coordinate and acting as identity elsewhere. The records coincide and the targets differ. These witnesses prove necessity. With no coordinate, the target type has exactly one element."),
            Entry("affine-recovery-key", "Key", "Evaluation key",
                "A Boolean order selector and a product input. False selects the forward composition."),
            Entry("affine-recovery-answer", "answer", "Evaluation response",
                "Return the full vector obtained by evaluating the selected composition at the key's input."),
            Entry("affine-recovery-protocol", "Protocol", "Adaptive evaluation protocol",
                "Use a deterministic passive protocol with evaluation keys and full-vector responses."),
            Entry("affine-recovery-observe", "observe", "Evaluation transcript",
                "The passive transcript includes each queried key and its response in execution order."),
            Theorem("affine-recovery-budget", "adaptive_budget_iff", "Exact worst-case query budget",
                "A universally correct deterministic passive protocol with at most n evaluations on every factor pair exists if and only if I is empty or n is at least three. In particular the fixed queries P(0), P(1), Q(0) suffice on every nonempty product.",
                "The three fixed queries record both translations and the shared multiplier on every coordinate, by the fixed observation argument. For a two-query candidate, make the first response equal its input; the next key is now fixed by determinism. If there is no next key, or it selects the same order, use two constant-map pairs agreeing on the selected order and differing in the unseen order. If the next key selects the opposite order, compare the identity pair and a pair writing the respective input vectors as the two constant compositions. Their two transcripts agree, including any adaptive choice, and their targets differ. The budget forces termination after these equal responses. On an empty coordinate type the protocol may stop immediately."))));

    private static DocumentBlock Entry(string id, string name, string title, string statement) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement))), DescribeRole.Definition);

    private static DocumentBlock Theorem(string id, string name, string title, string statement, string proof) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement)), Paragraph(Text(proof))), DescribeRole.Theorem);
}
