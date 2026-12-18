using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SubspaceCodes;

internal sealed class BooleanChainRigidityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/SubspaceCodes/BooleanChainRigidity.";
    private static readonly LibraryNoteRef HitProbability = LibraryNoteRef.Create("D5/L/SetFamilies/hornpaprzyckiwalsh2026lym");
    private static readonly LibraryNoteRef Equality = LibraryNoteRef.Create("D5/L/SetFamilies/aydinian2014azidentities");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Literal Boolean maximal chains and equality for an unequal-weight Walsh score",
        H("Boolean chain rigidity and weighted Walsh equality"),
        Blocks(
            Paragraph(Text("Wenlin Zhang (AlyciaBHZ) supplied the original formalization. The classical Lubell count and equality case have independent literature sources. The formal arguments below give the literal permutation equivalence and use the count to classify equality for the parity and deletion score.")),
            Node("boolean-chain-positions", "Prefix positions", "positions", DescribeRole.Definition,
                AssessedProvenance.FromRepo(),
                "In Fin n, positions n r consists of indices strictly below r. It includes the empty prefix and is all of Fin n when r is at least n."),
            Node("boolean-chain-cell", "Cell of a permutation chain", "chainCell", DescribeRole.Definition,
                AssessedProvenance.FromRepo(),
                "Map the prefix through the permutation. The cell has cardinality r when r is at most n."),
            Node("boolean-chain-fiber-equivalence", "Split a permutation into two bijections", "fiberEquiv",
                DescribeRole.Definition, AssessedProvenance.FromRepo(),
                "Wenlin Zhang’s typed equivalence restricts a permutation with cell s at a natural cut r to the prefix and its complement. The targets are s and its complement. The inverse glues the two bijections. The equivalence covers empty blocks and remains defined when a size mismatch makes both sides empty."),
            Node("boolean-chain-fiber-card", "Cardinality of a permutation fiber", "chain_fiber_card",
                DescribeRole.Theorem, AssessedProvenance.FromLiterature(HitProbability),
                "For any subset s of Fin n, exactly |s|! (n − |s|)! permutations have cell s at rank |s|. Horn, Paprzycki and Walsh give the probability that a uniform maximal chain contains s in arXiv:2612.22488v1, §2, p. 5. There is one chain per ordering, so multiplying by n! gives the fiber cardinality. Zhang’s formal proof uses fiberEquiv and a permutation witnessing equal block sizes to obtain the two factorial counts, including 0! at an endpoint."),
            Node("boolean-chain-exact-hit-count", "The factorially cleared Lubell count", "exact_hit_count",
                DescribeRole.Theorem, AssessedProvenance.FromLiterature(HitProbability),
                "For a finite antichain in Fin n, the number of permutations with a hit at some rank at most n is the sum of |s|! (n − |s|)! over its members s. This is the factorial form of David Lubell’s 1966 chain count. The proof counts the disjoint union of the literal fibers. The antichain condition prevents double counting, since the empty set and the full set share every chain when n is positive. For n = 0 there is one permutation, and it hits exactly when the family contains the empty set."),
            Node("boolean-chain-rank-rigidity", "Hitting every maximal chain characterizes an entire rank",
                "rank_of_hits_all_chains", DescribeRole.Theorem, AssessedProvenance.FromLiterature(Equality),
                "For a set antichain A of subsets of Fin (n + 1), every permutation has a prefix cell in A at some rank at most n + 1 if and only if A consists of every subset of one such rank. Each chain has at most one hit. Swapping adjacent positions changes only the separating cut, so two adjacent chains must agree on the hit rank. These swaps generate all permutations, and every subset occurs as a prefix. The reverse reads the chosen rank on each chain. Without the antichain hypothesis, the entire Boolean lattice in positive dimension hits every chain and contains more than one rank."),
            Describe.Lean(DescribeId.Create("weighted-walsh-inverse-plateau"),
                DeclarationHandle.Create(Prefix + "weightedWalsh_inverse_plateau"),
                H("Exact weighted Walsh saturation characterizes a full plateau rank"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Work over an ordered field with n + 1 coordinates, 0 < b ≤ a ≤ wᵢ, an arbitrary signed shift t, and a positive natural cap M on the binomial sizes of ranks k with k modulo 2 equal to p. The unnormalized score sum is M b if and only if there is a rank r at most n + 1 of parity p and size choose(n + 1, r) = M. The active predicate is exactly rank r, and every subset at rank r satisfies |x| ≤ a.")),
                    Paragraph(Text("For a subset U the signed residual is x = t − Σᵢ wᵢ + 2Σᵢ∈U wᵢ. Write K for pairParity a b x and L for discardTent a b x. The score is K + L at parity p and −K + L elsewhere. Here K is (|x + (a + b)| + |x − (a + b)| − |x + (a − b)| − |x − (a − b)|)/4 and L is max(0, b − ||x| − a|)/2. A site is active precisely when its parity is p and K > 0.")),
                    Paragraph(Text("Separation makes the active family an antichain. The rank cap bounds its cardinality. Its scores are at most b and all other scores are nonpositive. Exact saturation forces the active family to have M members, every active score to equal b, and every other score to be zero. The literal chain equality forces one entire rank. At an active site K + L = b holds exactly on the closed window |x| ≤ a. The reverse applies WeightedCircuitSharp.rank_plateau_attains to this window and the exhibited rank.")),
                    Paragraph(Text("The separation uses the lower weight bound a ≤ wᵢ for comparable sets, and the score bounds use b ≤ a. For each rational example below, Lean verifies the remaining hypotheses, the score sum M b = 1, and the failure of the rank conclusion. The parameters are ordered as (a, b, t, w, p, M).")),
                    Paragraph(Text("Without b ≤ a, take (0, 1, 0, (0), 0, 1). Both subsets have x = 0, K = 0 and L = 1/2. Both score 1/2, while the active family is empty.")),
                    Paragraph(Text("Without a ≤ wᵢ, take (1, 1, −3/2, (0, 0), 0, 1). All residuals are −3/2 and K = L = 1/4. The empty and full sets score 1/2 each and are both active, at different ranks. The singletons score zero.")),
                    Paragraph(Text("Without the eligible-rank cap, take (1, 1, 4/3, (1, 1), 1, 1). The empty set scores −1/3, each singleton scores 2/3, and the full set scores zero. The two singletons are active with x = 4/3, outside the closed plateau. Rank 1 is the only eligible rank and has size 2, exceeding M.")),
                    Paragraph(Text("The weights may differ and t has either sign. When |x| = a, K = L = b/2, so the endpoint is included. At |x| = a + b, both terms vanish. The ranks 0 and n + 1 and the case a = b are included. The parity parameter is any natural number, with saturation forcing p to be 0 or 1. Positivity matters. At b = 0 both terms vanish and the active set is empty, and with M = 0 an ineligible parity and a shift far outside the support allow equality with no active rank."))),
                DescribeRole.Theorem),
            Paragraph(Text("Zhang reported a finite replay of all 197 antichains in dimensions 1–4 and 47,040 literal integer-score cases, including 5,438 equalities. The reported replay covers these finite cases. The quantitative one-site deficit and directional loss remain open here.")))));

    private static DocumentBlock Node(string id, string title, string declaration, DescribeRole role,
        AssessedProvenance provenance, string statement) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), provenance, Blocks(Paragraph(Text(statement))), role);
}
