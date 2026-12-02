using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.Forbidden;

internal sealed class MiyaderaWeightedTeacherDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Words/Forbidden/MiyaderaWeightedTeacher.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Automata/miyadera2026habit");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A single surplus weight makes the prescribed strategy suboptimal at arbitrarily large lengths.",
        H("A counterexample to the weighted teacher conjecture"),
        Blocks(
            Describe.Lean(DescribeId.Create("miyadera-weighted-teacher-claim"),
                DeclarationHandle.Create(Prefix + "claim"),
                H("Eventual optimality in Conjecture 8.1"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("A key is a Boolean word of length n containing neither TTT nor FFF "
                        + "as a contiguous factor. Its signed surplus is the number of true letters "
                        + "minus the number of false letters. Only keys with strictly positive surplus "
                        + "are sampled. Each such key receives weight w evaluated at its surplus.")),
                    Paragraph(Text("The marginal at a coordinate sums the key weights with sign plus "
                        + "for true and minus for false, as in equation (2). The score of a Boolean "
                        + "guess word is the sum of each key weight times the number of matching "
                        + "coordinates, divided by the sum of the key weights. A nonzero marginal "
                        + "implies a positive denominator under the nonnegativity hypothesis.")),
                    Paragraph(Text("For every real-valued weight on positive integers that is "
                        + "nonnegative and nonzero at some positive integer, the claim requires one "
                        + "threshold N. At every length n at least N and at least seven with some "
                        + "nonzero marginal, every Boolean guess word must score at most as much as "
                        + "pattern (1). That pattern guesses false at one-based positions 3 and "
                        + "n − 2 and true elsewhere. Lean uses zero-based coordinates and a weight "
                        + "on natural numbers whose value at zero is unused."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("miyadera-weighted-teacher-refuted"),
                DeclarationHandle.Create(Prefix + "result"),
                H("A fixed weight forces a better sixth guess"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Fix w(d) = 2^(d²) and let n = 3k + 2 with k at least three. "
                        + "The false letters split a key into gaps of at most two true letters. "
                        + "At least k false letters are required, and equality fills every gap "
                        + "with two true letters, giving the key (TTF)^k TT. Its surplus is k + 2. "
                        + "Every other sampled key has surplus at most k.")),
                    Paragraph(Text("There are fewer than 2^(3k + 2) other keys. Their combined weight "
                        + "is below 2^(k² + 3k + 2), which is less than the distinguished key's "
                        + "weight 2^((k + 2)²). The distinguished key gives a negative sixth "
                        + "marginal. Pattern (1) guesses true there, and changing that guess to "
                        + "false strictly improves the expected score. Taking k = max(N, 3) "
                        + "defeats every proposed threshold N with the same weight."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("miyadera-2026-weighted-teacher"),
                    ResolutionKind.Refuted)))));
}
