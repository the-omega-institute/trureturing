using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FairDivision;

internal sealed class AnholcerMenuRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/FairDivision/AnholcerMenuRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/anholcer2026fairdrafts");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two fixed six-turn words cannot guarantee EFX for four agents with positive Borda scores.",
        H("Anholcer et al., Problem 7.4, first question"),
        Blocks(
            Node("profile", "Positive Borda profiles", "Profile",
                "Each of the four agents gives a permutation of all six goods, best first. "
                + "The good at zero-based position r has score 6 minus r. This is equivalent to giving a bijection from the goods to the scores 1 through 6.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("draft", "Sincere picking", "draft",
                "Given a list of called agents and a list of remaining goods, the draft records the current agent and a good of greatest score to her, removes that good, and recurs. "
                + "It stops once the word or the remaining goods are exhausted. In the question the run starts with all six distinct goods, and every word has six turns.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("efx", "Envy-free up to any good", "EFX",
                "For every ordered pair of distinct agents and each good in the target bundle, the observer values her own bundle at least as much as the target bundle after deleting that good. "
                + "Bundles collect the goods assigned in the draft and values add the observer's scores. A target with an empty bundle has no deletion to check.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("claim", "Two fixed words suffice", "claim",
                "Problem 7.4 (Menus), p. 14 of arXiv:2612.02800v1, asks \"Do two words suffice for K₄?\" "
                + "There exist two words, each a list of six labels from the four agents, such that for every positive Borda profile at least one of those words gives an EFX draft. "
                + "A word may omit agents, and the two words may coincide.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("result", "Every pair of words misses a profile", "result",
                "On the unanimous profile at least one word in a covering pair must pass. The checker enumerates every six-letter word and verifies that all passing words are agent relabelings of 123344, 123434, or 123443. "
                + "Each of the five certificate profiles found in the preregistered probe (#39114) defeats all three displayed words. For each of the 4096 possible second words, at least one of those five profiles also defeats it. "
                + "Renaming agents in both words and the selected profile preserves the assignments of goods and all EFX comparisons.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source),
                StatementSource.FromAuthor(Disp(Seq(Neg, Sp, F.Id("claim")))),
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("anholcer-2026-problem-7-4-k4-menus"),
                    ResolutionKind.Refuted)))));

    private static DocumentBlock Node(string id, string title, string declaration, string text,
        DescribeRole role, AssessedProvenance provenance, StatementSource? statement = null,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(
            DescribeId.Create("anholcer-menus-" + id),
            DeclarationHandle.Create(Prefix + declaration),
            H(title), statement ?? StatementSource.WithoutFormula(), provenance,
            Blocks(Paragraph(Text(text))), role, resolution);
}
