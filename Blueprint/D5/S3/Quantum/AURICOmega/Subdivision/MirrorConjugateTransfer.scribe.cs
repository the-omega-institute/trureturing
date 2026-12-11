using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Subdivision;

internal sealed class MirrorConjugateTransferDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Subdivision/MirrorConjugateTransfer.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For a real multiplier lam and a field embedding sigma of Q(lam) into R with sigma(lam) > 0, a point of Q(lam) that reaches 1 or 2 after n mirror-line steps under lam has positive image, and the image reaches the same endpoint after n steps under sigma(lam); so rational starts that reach 1 or 2 under lam also do under sigma(lam), and the complete classification of rational starts for sigma(lam) gives it for lam.",
        H("Transfer of finite addresses to a positive real conjugate"),
        Blocks(
            Paragraph(Text(
                "The mirror-line reading mirrorStep lam sends t > 2 to lam (t - 2), the corner step, and t <= 2 to 2 / t - 1, the central step. " +
                "An orbit started in Q(lam) stays in Q(lam), and a ring homomorphism sigma : Q(lam) -> R carries it to a sequence of reals. " +
                "When sigma(lam) > 0 and the orbit reaches 1 or 2, this sequence is the orbit of the image under mirrorStep sigma(lam): the same steps are taken in the same order. " +
                "Rational starts are fixed by sigma, so a rational start with a finite address under lam has one under sigma(lam), and the complete classification of rational starts for sigma(lam) gives it for lam.")),
            Paragraph(Text(
                "Literature. Transferring finite expansions along a real Galois conjugate is a standard device for beta-expansions (Schmidt, On periodic expansions of Pisot numbers and Salem numbers, Bull. London Math. Soc. 12 (1980), 269-278). " +
                "No source stating this transfer for the mirror-line reading was found; not finding a source does not show that none exists. " +
                "The statements below are derived in this repository, and no claim of priority is made.")),
            Describe.Lean(
                DescribeId.Create("mirror-transfer-field"),
                DeclarationHandle.Create(Module + "iterate_map_of_hits"),
                H("Points of the field"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let lam be real, sigma : Q(lam) -> R a ring homomorphism with sigma(lam) > 0, and t in Q(lam) such that the orbit of t under mirrorStep lam is 1 or 2 after n steps. " +
                        "Then sigma(t) > 0, and the orbit of sigma(t) under mirrorStep sigma(lam) is at the same point after n steps. No hypothesis on lam itself is used: it need not be algebraic or lie in (0, 1). " +
                        "The proof is induction on n carrying sigma(t) > 0. A non-positive point stays non-positive, so t > 0. If the first step is a corner step to u = lam (t - 2), the induction hypothesis gives 0 < sigma(u) = sigma(lam) (sigma(t) - 2), so sigma(t) > 2 and the conjugate orbit also takes a corner step. " +
                        "If it is a central step to u = 2 / t - 1, the induction hypothesis gives 0 < 2 / sigma(t) - 1, so 0 < sigma(t) <= 2 and the conjugate orbit also takes a central step.")),
                    Paragraph(Text(
                        "The hypothesis sigma(lam) > 0 is needed. The cubic 3x^3 - 18x^2 + 2x + 2 is irreducible over Q, with roots about -0.2771, 0.4101 and 5.8670. " +
                        "With lam the root 0.4101 and sigma sending it to 5.8670, the start 21/10 reaches 2 in five steps under both positive roots, through the steps corner, central, corner, corner, corner (the elements x / 10, -30 x^2 + 180 x - 21, 20 - 3x, -3 x^2 + 18 x and 2 of Q[x] / (f)), as the theorem says. " +
                        "Under the negative root the first step leads to the negative point x / 10, and the orbit never reaches 1 or 2. " +
                        "This example was checked in exact arithmetic in Q[x] / (f), with the branches decided by evaluation at the roots to 30 digits, and is not compiled. " +
                        "sigma(lam) = 0 only occurs for lam = 0, where the conclusion is immediate."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-transfer-rational"),
                DeclarationHandle.Create(Module + "iterate_map_of_hits_rat"),
                H("Rational starts"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let lam be real and sigma : Q(lam) -> R with sigma(lam) > 0. If a rational q reaches 1 or 2 after n steps of mirrorStep lam, it reaches the same point after n steps of mirrorStep sigma(lam). " +
                    "This is the previous theorem at t = q, since sigma fixes rationals. The same cubic example shows that sigma(lam) > 0 is needed."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-transfer-classification"),
                DeclarationHandle.Create(Module + "mirrorStep_hits_iff_of_pos_conj"),
                H("Transfer of the complete classification"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let lam be real and sigma : Q(lam) -> R with sigma(lam) > 0. If the rational starts that reach 1 or 2 under mirrorStep sigma(lam) are exactly those with q = 1 or 4 (-2)^k (q - 1) = q + 2 for some k, the same holds under mirrorStep lam. " +
                    "By mirrorStep_hits_iff_forall_iff of the conjugate-disc module the classification is equivalent to the statement that no point lam x with x > 0 rational reaches 1 or 2; the first theorem at t = lam x transfers a hit of lam x under lam to a hit of sigma(lam) x under sigma(lam). " +
                    "Only this direction is stated. When lam and sigma(lam) are conjugate, the statement applied to an embedding in the opposite direction gives the converse; that equivalence needs the construction of the reverse embedding and is not stated here."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "Classification of the statements: the content is in the transfer of points of the field; the rational form is its instance at a rational point, and the transfer of the classification combines it with the criterion of the conjugate-disc module.")))));
}
