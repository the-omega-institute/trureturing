using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Zeros.GRH.New;

internal sealed class MainDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Main", H("Main"),
        Blocks(
            Paragraph(Text("The finite-dimensional comparison in star_inequality uses one admissible Data P and the single family supplied by Data.exists_family_covolumeSq_le. Write d = D.rowDim > 0, u = D.budget, L = D.logB · u, H = D.mainHeight, R = D.remainder and h = H − mR + L. The selected family y is independent with (1 − 4/b²)d ≤ n ≤ d, has index δ ≤ 5d log(1 + b²)u, and satisfies the all-conjugate squared-covolume bound with exponent V = nh.")),
            Paragraph(Text("Applying Data.integral_forms_long to that exact y, index certificate and covolume bound gives d(H − 3L) ≤ nh + 2δ. The number h has no nonnegativity hypothesis. The identity nh = dh + (d − n)(−h) retains its sign, and abs_mainHeight_add_remainder_le supplies −h ≤ b² x⁹⁹. Because 0 ≤ d − n ≤ 4d/b², the omitted dimensions cost at most 4d x⁹⁹.")),
            Paragraph(Text("Combining the dimension and index bounds therefore gives d(H − 3L) ≤ d(H − mR + L + 4x⁹⁹ + 10 log(1 + b²)u). Divide by the positive d and cancel the same H on the two sides to obtain mR ≤ 4L + 4x⁹⁹ + 10 log(1 + b²)u. The admissible scale inequalities absorb this sum into (log b)²u = f a (log b)⁵. This is the conclusion of star_inequality; it uses neither a second row family nor an unsigned replacement for h.")),
            Paragraph(Text("The readable star_inequality in New.Reduction.MainInequality makes the adapters explicit: enough_forms chooses t, span_short_integralRamified_eq_top supplies the short integral source set, and a basis is selected from its normalizedPoincare images. indexLe_normalizedPoincare bounds the index of those same basis vectors, while TwistedLattice.covolumeLe_of_normSqAt_le bounds their covolume. Both certificates are passed together to the readable integral_forms_long.")),
            Paragraph(Text("In the readable final comparison, loss = f a (log b)⁴ and the same selected basis has V = n(mainAmount − m · totalRemainder + loss). The proof uses mainAmount ≥ 0 and n ≤ targetDim to compare n(mainAmount + loss) with targetDim(mainAmount + loss). Combining this with C gives n · m · totalRemainder ≤ targetDim · (4 loss + 2 indexPerDim), where indexPerDim = 10 log(1 + 2b²) errorUnit. Now n ≥ targetDim/2 > 0 and 2(4 loss + 2 indexPerDim) ≤ f a (log b)⁵ give the readable star inequality. The compact proof instead charges the signed missing-dimension term using abs_mainHeight_add_remainder_le. The two arguments preserve their respective normalization and error bounds; their shared conclusion does not identify their intermediate scalars.")),
            Paragraph(Text("The remainder is still an arithmetic prime-sum discrepancy: remainder_eq gives R = a(|thick| · (primeError(d₀, N₀, x) − primeError(d₀, N₀, x₁)) + |tops| · primeError(d₀, 1, x₁)), where d₀ = P.d is the positive auxiliary prime defining ℚ(√−d₀). The modulus-one term retains the quadratic-twist weights in primeError. The subsequent eventually_primeError_le_rpow uses admissible data and the polar window criterion before New.grh derives half-plane nonvanishing. The conditional zero-symmetry statement below is one final step, not the finite-dimensional comparison itself.")),
            Paragraph(Text("The inequality (⋆) from Theorems A to C, the one-sided bound and Dirichlet GRH. Half-plane nonvanishing, with the principal character pole at s = 1 excepted, places Dirichlet zeros in 0 < Re s < 1 on the critical line. For ζ, the conclusion excludes s = 1 and the trivial zeros −2, −4, ….")),
            Describe.Lean(DescribeId.Create("source-result"),
                DeclarationHandle.Create("D5/S3/Zeros/GRH/New/Main.zeta_zeros_on_line"),
                H("zeta_zeros_on_line"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Zeros/alpoge2026dirichletgrh")),
                Blocks(Paragraph(Text("Assume h: no Dirichlet L-function vanishes in Re s > 1/2 (the pole at s = 1 excepted). Then the Riemann hypothesis holds: every zero s ≠ 1 of ζ other than −2, −4, … has Re s = 1/2.")))))));
}
