using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.Cayley;

internal sealed class Song1015Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Permutation/Cayley/Song1015";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Natural multiset-pointing decomposition for Song's Problem 10.5.",
        H("Multiset pointings of Cayley avoiders"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("result"),
                DeclarationHandle.Create(Module + ".result"),
                H("The ordered species equivalence"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley")),
                Blocks(
                    Paragraph(Text("Take natural numbers m and ℓ with r = m + ℓ > 0 and let F be the species of Cayley words avoiding the scattered pattern 1^m 2 1^ℓ. For each positive suffix size s the summand is the sum of F pointings of orders j from zero through min(s, r − 1), followed by ⊙ Eₛ. Here ⊙ is Song's ordinal product. The initial segment carries the pointed avoider and the final segment carries the unique size-s structure. The empty summand contributes the unique object in degree zero.")),
                    Paragraph(Text("The family ranges over finite linear orders, and its forward map commutes with every increasing bijection. Each component is an equivalence with both inverse laws. In a nonempty word the map deletes all s copies of the minimum and lowers the other ranks by one. A word using k + 1 ranks thus yields a prefix avoider using k ranks.")),
                    Paragraph(Text("If s < r, the weakly increasing gaps of the deleted copies are unconstrained. If s ≥ r, put sentinels at 0 and at the prefix length. Avoidance of any occurrence using the minimum forces the gap interval from m through s − ℓ + 1 to be constant. Compress the interval, keeping any prescribed sentinel, to retain min(s, r − 1) gaps. Drop the initial gap marks to obtain a multiset of the prefix labels. The number dropped is recovered from the pointing order, and the compressed gap sequence expands uniquely before reinsertion.")),
                    Paragraph(Text("A size-j multiset of p prefix positions contributes binomial(p + j − 1, j), with one empty multiset for j = 0. For positive j, the coefficient of xⁱF⁽ⁱ⁾ in the pointing series is binomial(j − 1, j − i) divided by i! for 1 ≤ i ≤ j. The order-zero operation is the identity.")),
                    Paragraph(Text("The forced interval and the ordinary-word counting weight occur in Burstein and Mansour, §6.2, Theorem 13. Cerbai, Claesson, Ernst and Golab, Proposition 8.3, relate ordinary word counts to Cayley counts. Song's Proposition 5.6 gives the ordinal product for 1121."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("song-2026-cayley-problem-10-5"),
                    ResolutionKind.Proved)),
            Definition("pointing", "Pointing", "A multiset on a given label type with prescribed cardinality j."),
            Definition("peak-pattern", "peakPattern", "The pattern of length m + ℓ + 1 is rank 1 at the zero-based position m and rank 0 elsewhere."),
            Definition("avoider", "Avoider", "A surjective word of length n on the k rank values with no scattered occurrence of the peak pattern."),
            Definition("cut", "Cut", "A positive suffix size s at most n. The prefix has length n − s."),
            Definition("avoiders", "Avoiders", "The disjoint sum of the avoider types over all exact alphabet sizes k."),
            Definition("pointed-parts", "PointedParts", "The sum of the empty case and the positive cuts, each with a prefix avoider and a multiset of prefix positions of cardinality at most min(s, m + ℓ − 1). This is the rank-coordinate model of the ordinal products ⊙."),
            Definition("avoiders-on", "AvoidersOn", "Surjective rank words on the given finite chain. Occurrences are tested after taking its increasing enumeration."),
            Definition("parts-on", "PartsOn", "The pointed parts in the increasing rank coordinates of the given finite chain."),
            Definition("relabel-word", "relabelWord", "Transport a word along an increasing bijection by precomposing it with the inverse."),
            Definition("relabel-parts", "relabelParts", "Transport a cut, prefix avoider and multiset along an increasing bijection. In rank coordinates it preserves the cut, ranks and multiplicities."))));

    private static DocumentBlock.Describe Definition(string id, string name, string explanation) =>
        Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create(Module + "." + name),
            H(name),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley")),
            Blocks(Paragraph(Text(explanation))),
            DescribeRole.Definition);
}
