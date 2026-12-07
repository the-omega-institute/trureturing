using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry.JohnsonRaviLowResidues;

internal sealed class JohnsonRaviLowResiduesTwentyFiveDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFive";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/johnsonravi2026additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The attained ordered triple maxima at residues 25 and 56 modulo 81.",
        H("Johnson–Ravi Problem 7.1 at residue distance twenty-five"),
        Blocks(
            Claim("greatest_ordered_triple_count_twenty_five_unconditional", "The attained natural maximum",
                "Let n, s and t be natural numbers with 27 ≤ s ≤ 81 and s, t ≤ 3ⁿ. Suppose t is congruent to 25 or 56 modulo 81. Among finite subsets A and B of (ℤ/3ℤ)ⁿ of sizes s and t, the greatest number of ordered triples (a, b, b′) with a ∈ A, b, b′ ∈ B and a + b = b′ is st − 25(s − 25).",
                "If at most 27 shifts in A have loss below 25, the bound on 27 shifts controls their total. Otherwise four independent low-loss shifts determine a rank-four subspace. Majority rounding gives two sets of edits and is stable along every low-loss shift. The difference of the edit sizes is 25 in the ordinary case and 56 in the wrapped case. The ordinary estimate allows all low-loss directions. The edit mass budget limits the two possible size differences. When there is a wrapped shift outside the span, the ambient transverse theorem applies directly to the two edits in decreasing size order. The remaining wrapped case uses the horizontal estimate.",
                "For n ≥ 4 and s ≥ 28, attainment uses the construction with full rank-four cosets and a partial coset, with complementation for residue 56. For n ≥ 4 and s = 27 it uses the 27-shift maximum. In dimension three feasibility forces s = 27 and t = 25, and every ordered pair in B determines exactly one shift in A."),
            Claim("problem_7_1_twenty_five_unconditional", "The attained signed maximum",
                "Under the same hypotheses, put r = t mod 81. In ℤ the greatest count is s(t − r) + r² − (81 − s) max(0, r − 27, 2r − 81). The last maximum is 0 when r = 25 and 31 when r = 56. For each residue the expression equals the integer cast of the attained natural maximum."))));

    private static DocumentBlock.Describe Claim(string declaration, string title, params string[] paragraphs) =>
        Describe.Lean(
            DescribeId.Create("johnson-ravi-low-residues-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(System.Array.ConvertAll(paragraphs, paragraph => Paragraph(Text(paragraph)))),
            DescribeRole.Theorem);
}
