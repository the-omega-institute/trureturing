using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.Asymptotic;

internal sealed class BosmaConjecture20Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Recurrence/Asymptotic/BosmaConjecture20.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Asymptotics/fokkinkjoshi2025hiccup");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The unique positive metallic-mean tail is the limit of ordinary truncations and has "
        + "the Beatty floor predicted by Bosma, Dekking, and Steiner.",
        H("Bosma–Dekking–Steiner Conjecture 20"),
        Blocks(
            Definition("base", "base", "Partial denominators",
                "The parameter u is a positive integer. The partial denominator at index n is "
                + "un − 1 in Equation (11) of Fokkink and Joshi, arXiv:2507.16956v4, Section 4."),
            Definition("beatty-line", "beattyLine", "The metallic-mean Beatty line",
                "For a = (u + √(u² + 4))/2 and D = 2a − u, the line is xₙ = an − (1 + a)/D. "
                + "The slope is the existing metallicValue u and floors take values in the integers."),
            Definition("ordinary-truncation", "ordinaryTruncation", "Finite continued-fraction tails",
                "At depth k from index n, start at index n+k with its partial denominator "
                + "u(n+k) − 1 and step backward by y ↦ uj − 1 + j²/y for j from n+k−1 down to n. "
                + "Depth zero returns the partial denominator at n. At u = n = 1 this is zero, "
                + "and every denominator used in a backward division at positive indices is positive."),
            Describe.Lean(
                DescribeId.Create("bosma-conjecture-20-result"),
                DeclarationHandle.Create(Prefix + "conjecture20"),
                H("The unique positive initial value and its Beatty floors"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "For each natural u ≥ 1 there is exactly one real initial value s₁ "
                        + "whose forward orbit sₙ₊₁ = n²/(sₙ − un + 1) is positive at every n ≥ 1. "
                        + "The value at index zero is unrestricted. Positivity makes the forward "
                        + "recurrence equivalent to Equation (13), expressed by IsTail u (−1).")),
                    Paragraph(Text(
                        "For every such tail t and every fixed n ≥ 1, the ordinary depth-k "
                        + "truncations converge to tₙ as k tends to infinity, and ⌊tₙ⌋ = ⌊xₙ⌋. "
                        + "For all sufficiently large k at that index, the finite truncation "
                        + "itself has floor ⌊xₙ⌋.")),
                    Paragraph(Text(
                        "Set c = (a − 1)/D and Bₙ = c²/(a(n+c)). One backward step maps the "
                        + "next closed interval [xₙ₊₁, xₙ₊₁+Bₙ₊₁] into (xₙ, xₙ+Bₙ]. "
                        + "The comparison of backward iterates contracts by at most 1/(ua), "
                        + "absorbing ordinary terminal data and any positive recurrence solution. "
                        + "A quadratic norm at m = ⌊xₙ⌋ + 1 gives xₙ + Bₙ < m, so the limit lies "
                        + "strictly inside the floor interval. Convergence then gives the eventual "
                        + "finite-truncation floors."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("bosma-dekking-steiner-conjecture-20"),
                    ResolutionKind.Proved)))));

    private static DocumentBlock Definition(string id, string name, string title, string prose) =>
        Describe.Lean(
            DescribeId.Create("bosma-conjecture-20-" + id),
            DeclarationHandle.Create(Prefix + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);
}
