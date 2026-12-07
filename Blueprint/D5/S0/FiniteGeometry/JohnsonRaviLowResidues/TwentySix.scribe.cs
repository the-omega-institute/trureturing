using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry.JohnsonRaviLowResidues;

internal sealed class JohnsonRaviLowResiduesTwentySixDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySix";
    private const string Hypotheses =
        "Let n, s and t be natural numbers with 28 ≤ s ≤ 81, s ≤ 3ⁿ, and t < 3ⁿ. "
        + "Put r = t mod 81 and suppose r = 26 or r = 55. "
        + "For finite subsets A and B of (ℤ/3ℤ)ⁿ of sizes s and t, count the ordered triples "
        + "(a, b, b′) ∈ A × B × B satisfying a + b = b′. ";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/johnsonravi2026additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Attained ordered triple maxima at residues 26 and 55 modulo 81.",
        H("Johnson–Ravi Problem 7.1 at residue distance twenty-six"),
        Blocks(
            Paragraph(Text(
                "On this residue slice, the published Problem 7.1 domain requires s < 3^(n − 1) and 0 < t < 3ⁿ. "
                + "The size condition implies s ≤ 3ⁿ, and the residues force t > 0. "
                + "The stated range also includes n = 4, s = 28, t = 26, where both formulas give the attained maximum 676. "
                + "This example lies in the range of Johnson–Ravi Theorem 4.2.")),
            Claim("greatest_distance26", "The attained natural maximum",
                Hypotheses + "The greatest attainable count in ℕ is st − 26(s − 26), with natural-number subtraction.",
                "The upper bound applies a loss inequality to low-loss shifts via majority rounding along four independent shifts of minimum total loss. "
                + "The two rounding edits have size difference 26 or 55. The ordinary, horizontal wrapped, and transverse wrapped cases give the required bound. "
                + "The score-reduction theorem then gives the attained maximum."),
            Claim("problem_7_1_distance26", "The attained signed maximum",
                Hypotheses + "With counts viewed in ℤ, the greatest is "
                + "s(t − r) + r² − (81 − s) max(0, max(r − 27, 2r − 81)). "
                + "The inner correction maximum is 0 for r = 26 and 29 for r = 55. "
                + "This is the signed expression of the attained maximum for the two stated residues."))));

    private static DocumentBlock.Describe Claim(string declaration, string title, params string[] paragraphs) =>
        Describe.Lean(
            DescribeId.Create("johnson-ravi-low-residues-" + declaration.Replace('_', '-')),
            DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(System.Array.ConvertAll(paragraphs, paragraph => Paragraph(Text(paragraph)))),
            DescribeRole.Theorem);
}
