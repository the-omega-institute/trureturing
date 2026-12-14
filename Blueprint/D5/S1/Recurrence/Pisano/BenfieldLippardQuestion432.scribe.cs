using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.Pisano;

internal sealed class BenfieldLippardQuestion432Document : IScribeDocumentDefinition
{
    private const string Owner = "D5/S1/Recurrence/Pisano/BenfieldLippardQuestion432.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ArithUnits/benfieldlippard2025pisanozeros");
    private static readonly LibraryNoteRef Renault =
        LibraryNoteRef.Create("D5/L/renault2013periodrankorder");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A two-adic inequality on the two ranks determines when their least common "
            + "multiple modulus has one zero per Pisano period.",
        H("Benfield and Lippard's Question 4.32"),
        Blocks(
            Definition("integer-recurrence", "The integer K-Fibonacci recurrence", "kFib",
                "The initial terms are F₀ = 0 and F₁ = 1. The recurrence is "
                    + "Fⱼ₊₂ = K Fⱼ₊₁ + Fⱼ. In the repository's Lucas convention "
                    + "the coefficients are p = K and q = −1."),
            Definition("rank", "Rank of apparition", "rank",
                "For a positive modulus d, the Lucas entry point is the first positive index "
                    + "at which Fⱼ vanishes modulo d. The zero indices are its multiples."),
            Definition("recurrence-step", "The recurrence state modulo d", "kStep",
                "The state (x, y) maps to (y, Ky + x) modulo d. Iterating from (0, 1) "
                    + "gives the reductions of consecutive terms of the integer recurrence."),
            Definition("least-period", "Least positive Pisano period", "kPeriod",
                "For d > 0 this is the first positive return of (0, 1) and equals the "
                    + "order of the companion matrix with rows (K, 1) and (1, 0)."),
            Definition("zero-count", "Zero count in one period", "order",
                "Count every zero residue at indices from zero through period minus one. "
                    + "The multiples of the rank in this interval give the quotient "
                    + "of period by rank."),
            Describe.Lean(
                DescribeId.Create("question-4-32"),
                DeclarationHandle.Create(Owner + "question432_exact"),
                H("When the combined order is one"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "For every even integer K and positive natural moduli m and n, with "
                        + "at least one of m and n even, suppose the zero count at m is one "
                        + "and the zero count w at n is two or four. The zero count at "
                        + "lcm(m,n) is one exactly when v₂(rank at n) + v₂(w) ≤ v₂(rank at m). "
                        + "This gives both directions of the criterion asked for on printed "
                        + "page 14 of arXiv:2407.20048v2.")),
                    Paragraph(
                        Text("The rank and period lcm identities hold even when the "
                            + "moduli share factors. The two reductions detect zero terms "
                            + "and detect identity of companion powers. These laws are "
                            + "stated in Theorems 4.3 and 4.19 of the source. The period, "
                            + "rank and zero-count factorization is Theorem 4.2. The "
                            + "underlying laws are due to Renault. "),
                        Ref(Renault.Value)),
                    Paragraph(Text(
                        "Writing a and b for the positive ranks at m and n, the combined "
                        + "count is lcm(a, wb) / lcm(a, b). The denominator divides the "
                        + "numerator, so the quotient equals one exactly when wb divides "
                        + "lcm(a, b). Because w is two or four, only the exponent of two can "
                        + "obstruct that divisibility. The parity premises on K and on "
                        + "the moduli preserve the printed scope. The derivation uses "
                        + "positivity and the given local zero counts."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("benfield-lippard-2025-pisano-question-4-32"),
                    ResolutionKind.Proved)))));

    private static DocumentBlock Definition(string id, string title, string declaration, string prose) =>
        Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);
}
