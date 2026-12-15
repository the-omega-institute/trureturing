using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.FiniteFields;

internal sealed class QuarticTraceDegreeThreeDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Arith/FiniteFields/QuarticTraceDegreeThree";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/fernandokousik2026tracepolynomials");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For every e > 2, the polynomial in Fernando–Kousik Question 6.2 permutes a field of order 4^e exactly when e = 3.",
        H("Fernando–Kousik Question 6.2"),
        Blocks(
            Describe.Lean(DescribeId.Create("quartic-trace-degree-three-polynomial"),
                DeclarationHandle.Create(Module + ".displayedPolynomial"),
                H("The polynomial from Question 6.2"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "For q = 4 and e > 2, set n = 1 + 4^(e−2) + 4^(e−1) + 2·4^e "
                    + "and Sⱼ(X) = ∑_{0 ≤ i < j} X^(4^i). The displayed gₙ,₄ is "
                    + "Sₑ₋₁ Sₑ + S₂^(4^(e−2)) Sₑ₋₁ + Sₑ²."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("quartic-trace-degree-three-bijective-iff"),
                DeclarationHandle.Create(Module + ".displayed_bijective_iff"),
                H("Bijective evaluation exactly in degree three"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Let e > 2 and let K be any field of order 4^e. Write T for the trace "
                        + "to the quartic subfield. The bijective Frobenius substitution "
                        + "z = x^(4^(e−2)) reduces evaluation to F(z) = zT(z) + z^5 + z^8. "
                        + "In even degrees, T(1) = 0, so 0 and 1 both give zero.")),
                    Paragraph(Text(
                        "For e = 3, F(z) = z² + z⁸ + z¹⁷. The polynomial with exponents "
                        + "2, 8, 14, 20, 26, 32, 35, 41 and 44 and all coefficients one "
                        + "is a left inverse modulo X^64 + X. The degrees 5, 7 and 9 "
                        + "have exact collision certificates over binary polynomial quotient "
                        + "fields, which transfer to every field of the corresponding order.")),
                    Paragraph(Text(
                        "For odd e ≥ 11, put P(b) = b^9 + b^6 and R(b) = b^13 + b^10 + b^7. "
                        + "With Q = 4^e, elementary differencing bounds the quadratic sign sums "
                        + "by 8√Q using a polar radical of size at most 64. For phases with a "
                        + "nonzero R coefficient, each nonzero translate difference is of the "
                        + "same quadratic type, giving the bound 3Q^(3/4) on the original sums. "
                        + "Character orthogonality gives at least (Q − 24√Q − 36Q^(3/4))/16 > 0 "
                        + "elements b with T(P(b)) = 1 and T(R(b)) = 0.")),
                    Paragraph(Text(
                        "Set d = b^4 + b and u = 1 + d³. The two trace conditions give "
                        + "d ≠ 0 and T(u) = T(b^4u) = 0. The sum of u^(4^(2j)) for "
                        + "0 ≤ j ≤ (e−1)/2 gives y with y^4 + y = u. Then dy and dy + d "
                        + "are distinct inputs of trace zero with equal F values."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("fernando-kousik-2026-question-6-2"),
                    ResolutionKind.Proved)))));
}
