using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation;

internal sealed class WirdaneCyclotomicRefutationDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Combinatorics/Permutation/WirdaneCyclotomicRefutation";
    private const string Digest =
        "The diagonal at row two and order three refutes Wirdane's cyclotomic Catalan conjecture.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/wirdane2026combinatorial");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Gid, Digest, "evidence-not-specified-by-formal-manifest"),
        H("Wirdane's cyclotomic Catalan conjecture"),
        Blocks(
            Describe.Lean(DescribeId.Create("wirdane-cyclotomic-claim"),
                DeclarationHandle.Create(Gid + ".claim"), H("The conjectured diagonal identity"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("For all natural n and μ such that μ divides n + 1, the claim equates "
                        + "the cyclotomic diagonal entry with the binomial coefficient choosing (n + 1)/μ "
                        + "from n + 1, divided by μ. Section 6 sets every residue variable to "
                        + "ω = exp(2πi/μ). The divisor condition implies μ is positive.")),
                    Paragraph(Text("At k = n, the cumulative family of Definition 3.1 consists of "
                        + "all 312-avoiding permutations of size n. An occurrence has increasing indices "
                        + "whose first value is largest and second value is smallest. Definitions 6.1 and 6.2 "
                        + "group inversions by the residue of their larger value. Lean uses one-based values "
                        + "for this residue and indexes the same classes by 0 through μ − 1, where 0 "
                        + "represents μ. The common specialization gives each permutation the weight "
                        + "ω raised to its total inversion count."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("wirdane-cyclotomic-refutation"),
                DeclarationHandle.Create(Gid + ".result"), H("Row two at order three refutes the identity"),
                StatementSource.FromAuthor(F.Disp(F.Seq(F.Neg, F.Sp, F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Take n = k = 2 and μ = 3, so μ divides n + 1. "
                    + "The identity 12 and the transposition 21 both avoid 312 and exhaust the family. "
                    + "They contribute 1 and ω respectively. The proposed value is the binomial "
                    + "coefficient choosing one from three, divided by three, which equals 1. "
                    + "The primitive cube root ω is nonzero, so the equality 1 + ω = 1 is impossible."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("wirdane-2026-cyclotomic-catalan"),
                    ResolutionKind.Refuted)))));
}
