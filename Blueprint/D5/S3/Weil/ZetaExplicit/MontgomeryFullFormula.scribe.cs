using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.ZetaExplicit;

internal sealed class MontgomeryFullFormulaDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Weil/ZetaExplicit/MontgomeryFullFormula";

    private static readonly LibraryNoteRef PairCorrelation =
        LibraryNoteRef.Create("D5/L/Weil/baluyotgoldstonsuriajayaturnagebutterbaugh2024paircorrelation");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The full Montgomery zero sum has an exact Weil formula.",
        H("The shifted exponential test and the full zero sum"),
        Blocks(
            Describe.Lean(DescribeId.Create("full-montgomery-explicit-formula"),
                DeclarationHandle.Create(Owner + ".full_montgomery_explicit_formula"),
                H("The explicit formula with the two log-prime evaluations"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(PairCorrelation),
                Blocks(
                    Paragraph(Text("Take x ≥ 1 and a real height t. The test is exp(−|u − log x|) exp(−itu), "
                        + "with Fourier convention ∫ k(u) exp(iru) du. The frozen riemannHypothesis in "
                        + "D5.S3.Zeros.GRH gives the real ordinate γ as the spectral parameter of "
                        + "each nontrivial zeta zero. Its contribution to the zero sum is "
                        + "2 exp(i(γ − t) log x)/(1 + (γ − t)²) times its analytic multiplicity.")),
                    Paragraph(Text("The sum equals the two Fourier evaluations at ±i/2, minus both "
                        + "log-prime sums, plus the Gamma integral with factor 1/(2π). The positive "
                        + "log-prime sum has coefficient Λ(n) min(n/x, x/n)/√n and phase exp(−it log n). "
                        + "The reflected sum has coefficient Λ(n)/(x n√n) and phase exp(it log n). "
                        + "Both prime series and the zero series converge absolutely. The Gamma "
                        + "integrand is integrable.")),
                    Paragraph(Text("To approximate exp(−|v|), subtract its translates by ±R divided by "
                        + "exp(R) + exp(−R). The tails cancel for |v| ≥ R. Smoothing with a normalized "
                        + "compact bump preserves an exponential envelope and yields a Fourier "
                        + "majorant of order (1 + r²)⁻¹ at each fixed height t. The two envelopes "
                        + "give dominated convergence on the zero, prime, pole and Gamma terms "
                        + "of the compactly supported Weil formula.")),
                    Paragraph(Text("Lemma 1 of Baluyot, Goldston, Suriajaya and Turnage-Butterbaugh "
                        + "groups the reflected prime series and Archimedean terms into estimates. "
                        + "The equality here retains those terms explicitly. A uniform mean-square "
                        + "bound on the arithmetic side is a further estimate."),
                        Ref("D5/S3/Weil/ZetaExplicit/Main"), Ref("D5/S3/Zeros/GRH"))),
                DescribeRole.Theorem))));
}
