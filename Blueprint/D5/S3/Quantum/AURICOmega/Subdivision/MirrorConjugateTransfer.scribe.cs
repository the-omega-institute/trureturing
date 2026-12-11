using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Subdivision;

internal sealed class MirrorConjugateTransferDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Subdivision/MirrorConjugateTransfer.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For a real multiplier lam and a field embedding sigma of Q(lam) into R with sigma(lam) >= 0, if a point t of Q(lam) reaches a point e of Q(lam) with sigma(e) > 0 after n mirror-line steps under lam, then sigma(t) > 0 and sigma(t) reaches sigma(e) after n steps under sigma(lam); so if every rational start that reaches 1 or 2 under sigma(lam) is on the trivial list, then the rational starts that reach 1 or 2 under lam are exactly the trivial list.",
        H("Transfer of finite addresses to a non-negative real conjugate"),
        Blocks(
            Paragraph(Text(
                "The mirror-line reading mirrorStep lam sends t > 2 to lam (t - 2), the corner step, and t <= 2 to 2 / t - 1, the central step. " +
                "An orbit started in Q(lam) stays in Q(lam), and a ring homomorphism sigma : Q(lam) -> R carries it to a sequence of reals. " +
                "When sigma(lam) >= 0 and the orbit ends at a point whose image is positive, this sequence is the orbit of the image under mirrorStep sigma(lam): the same steps are taken in the same order. " +
                "Rational starts are fixed by sigma, so a rational start that reaches 1 or 2 under lam reaches it under sigma(lam), and a classification of rational starts for sigma(lam) gives one for lam.")),
            Paragraph(Text(
                "Literature. Transferring finite expansions along a real Galois conjugate is a standard device for beta-expansions (Schmidt, On periodic expansions of Pisot numbers and Salem numbers, Bull. London Math. Soc. 12 (1980), 269-278). " +
                "No source stating this transfer for the mirror-line reading was found; not finding a source does not show that none exists. " +
                "The statements below are derived in this repository, and no claim of priority is made.")),
            Describe.Lean(
                DescribeId.Create("mirror-transfer-field"),
                DeclarationHandle.Create(Module + "iterate_map_of_pos"),
                H("Points of the field"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let lam be real, sigma : Q(lam) -> R a ring homomorphism with sigma(lam) >= 0, and t, e in Q(lam) such that t reaches e after n steps of mirrorStep lam and sigma(e) > 0. " +
                        "Then sigma(t) > 0, and sigma(t) reaches sigma(e) after n steps of mirrorStep sigma(lam). No hypothesis on lam itself is used: it need not be algebraic or lie in (0, 1). " +
                        "The proof is induction on n, generalizing t. If the first step is a corner step to u = lam (t - 2), the induction hypothesis gives 0 < sigma(u) = sigma(lam) (sigma(t) - 2), so sigma(lam) > 0 and sigma(t) > 2, and the conjugate orbit also takes a corner step. " +
                        "If it is a central step to u = 2 / t - 1, the induction hypothesis gives 0 < 2 / sigma(t) - 1, so 0 < sigma(t) <= 2 and the conjugate orbit also takes a central step. " +
                        "The instance t = q rational and e in {1, 2}: a rational start that reaches 1 or 2 under lam reaches it under sigma(lam) after the same number of steps.")),
                    Paragraph(Text(
                        "The hypothesis sigma(e) > 0 is needed. Let lam = 2 + sqrt 2 and sigma the conjugation, t = lam - 1 and n = 1, so that e = lam (t - 2) = sqrt 2. " +
                        "Then sigma(e) = -sqrt 2 and sigma(t) = 1 - sqrt 2 < 0, and the conjugate orbit takes the central step to -3 - 2 sqrt 2, which is not sigma(e). " +
                        "This is an exact hand computation and is not compiled.")),
                    Paragraph(Text(
                        "The hypothesis sigma(lam) >= 0 is needed. The cubic 3x^3 - 18x^2 + 2x + 2 is irreducible over Q, with roots about -0.2771, 0.4101 and 5.8670. " +
                        "With lam the root 0.4101 and sigma sending it to 5.8670, the start 21/10 reaches 2 in five steps under both positive roots, through the steps corner, central, corner, corner, corner (the elements x / 10, -30 x^2 + 180 x - 21, 20 - 3x, -3 x^2 + 18 x and 2 of Q[x] / (f)), as the theorem says. " +
                        "With sigma sending lam to the negative root, the first step leads to the negative point x / 10, and the orbit of 21/10 never reaches 1 or 2. " +
                        "This example was checked in exact arithmetic in Q[x] / (f), with the branches decided by evaluation at the roots to 30 digits, and is not compiled. " +
                        "sigma(lam) = 0 only occurs for lam = 0."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-transfer-classification"),
                DeclarationHandle.Create(Module + "mirrorStep_hits_iff_of_nonneg_conj"),
                H("Transfer of the classification"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let lam be real and sigma : Q(lam) -> R with sigma(lam) >= 0. If every rational start that reaches 1 or 2 under mirrorStep sigma(lam) satisfies q = 1 or 4 (-2)^k (q - 1) = q + 2 for some k, then the rational starts that reach 1 or 2 under mirrorStep lam are exactly those. " +
                    "A rational start that reaches 1 or 2 under lam reaches it under sigma(lam) by the previous theorem at t = q, so it is on the list; conversely every number on the list reaches 1 or 2 for every multiplier by iterate_eq_two of the mirror-line module. " +
                    "For the same reason the hypothesis is equivalent to the classification for sigma(lam). " +
                    "Whether sigma(lam) >= 0 is necessary for this theorem is not known; only the transfer lemma is known to fail without it."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "Classification of the statements: the content is in the transfer of points of the field; the transfer of the classification combines its instance at rational points with iterate_eq_two of the mirror-line module.")))));
}
