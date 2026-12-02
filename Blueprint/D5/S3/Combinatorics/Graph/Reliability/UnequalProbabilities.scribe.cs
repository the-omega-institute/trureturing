using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Reliability;

internal sealed class UnequalProbabilitiesDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Reliability/UnequalProbabilities.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/wuliluolai2026reliability");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Compatible two-edge cuts sharpen cycle-basis bounds for independent, unequal edge-failure probabilities.",
        H("Unequal-probability reliability with compatible cut correction"),
        Blocks(
            Describe.Lean(DescribeId.Create("weighted-reliability-event"),
                DeclarationHandle.Create(Owner + "weighted_reliability_event"),
                H("Weighted reliability event and squarefree odds expansion"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Let G be a finite connected edge-labelled multigraph and let C be a finite binary simple-cycle basis. Let L be a list of singleton and pair blocks whose index sets are pairwise disjoint and cover the basis indices. The two indices within a pair may coincide. This includes the preregistered case of a fixed partition into singletons and pairs of distinct indices. For each edge e choose an independent failure probability p_e in the closed interval [0,1]. Each local choice is the empty set or one label from the block's cycles, and a pair block can also choose a compatible unordered two-label set. The corrected choices retain only those whose actual deletion preserves spanning connectivity. A profile chooses one local set per block with pairwise disjoint labels, counting distinct profiles with the same union with their multiplicity.")),
                    Paragraph(Text("The exact reliability, defined as the sum of the Bernoulli masses of all connected deletions, is at most the corrected profile bound, which is at most the raw profile bound. If a pair block admits a compatible two-label deletion that disconnects the graph and has positive Bernoulli mass, the corrected bound is strictly smaller. The mass includes every chosen p_e factor and every unchosen (1-p_e) factor. It vanishes when the deletion includes an edge with p_e = 0 or omits an edge with p_e = 1.")),
                    Paragraph(Text("When every p_e is below 1, each bound factors as the product of all (1-p_e) times the sum of products of edge odds p_e/(1-p_e) over its disjoint profiles. This sum is the evaluation at those odds of the squarefree part of the product of the local choice polynomials. The coefficient of each squarefree monomial counts profiles with the corresponding recovered union and retains their full multiplicity."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exact-reliability-eq-thinning-probability"),
                DeclarationHandle.Create(Owner + "exactReliability_eq_thinningProbability"),
                H("Probability of connected Bernoulli thinning"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Under the finite product of the Bernoulli laws with parameters p_e, exact reliability equals the probability of the event that the surviving labels keep the original vertices connected. Every failed-label set has the product mass of its unique Boolean outcome, including when some parameters are zero or one."))),
                DescribeRole.Theorem),
            Paragraph(Text("In the four-label theta multigraph, the binary cycle basis consists of the two triangles sharing the length-two path. Pair the two basis indices in a single block. With failure probabilities 1/5, 2/5, 3/5 and 4/5, the shared-path cut has mass 4/625. Exact reliability and the corrected bound are both 443/625, while the raw bound is 447/625."))),
        []));
}
