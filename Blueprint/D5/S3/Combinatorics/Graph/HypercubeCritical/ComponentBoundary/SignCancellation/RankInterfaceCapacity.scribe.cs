using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.SignCancellation;

internal sealed class RankInterfaceCapacityDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/SignCancellation/RankInterfaceCapacity";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Signed rank-interface capacity",
        H("Coherent selections obey total and weighted degree bounds"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("rank-interface-three-level-capacity"),
                DeclarationHandle.Create(Module + ".seam_sum_le_three_level_supply"),
                H("The selected seam sum is bounded by three levels of admissible supply"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix a finite occupied lower set L, a finite upper candidate universe U, "
                        + "a decidable incidence relation, integer edge signs and integer lower phases. "
                        + "For an upper site q, let d(q) count its incident sites in L. An upper site "
                        + "is admissible when d(q) is at most three and every pair of its incident "
                        + "occupied lower sites has the same edge-sign times lower-phase product. "
                        + "The finite pairwise test is computable and is vacuous when d(q)=0. "
                        + "In the signed cube application, the signs and phases take values in {−1,1}. "
                        + "The hypothesis asks for equality of the transported integer phases.")),
                    Paragraph(Text(
                        "Let S be a selected upper set contained in U. Assume d(q) is at most three "
                        + "for every q in S, and supply an upper phase at each selected site such that "
                        + "every incident occupied lower phase transports to that upper phase. "
                        + "The latter condition implies pairwise agreement, so S consists of admissible "
                        + "sites. For j=1,2,3, let A_j be the admissible sites in U with d(q) at least j. "
                        + "Then sum over q in S of d(q) is at most "
                        + "min(|S|,|A_1|)+min(|S|,|A_2|)+min(|S|,|A_3|).")),
                    Paragraph(Text(
                        "For each selected q, the natural number d(q) in {0,1,2,3} equals the sum "
                        + "of the three indicators of d(q) being at least j. Interchanging the two "
                        + "finite sums expresses the seam edge count as the sum of the selected "
                        + "threshold cardinalities. Each selected threshold set is contained both "
                        + "in S and in A_j, giving the two cardinal bounds and hence their minimum."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("centered-b19-rank-five-capacity"),
                DeclarationHandle.Create(Module + ".listed_centered_b19_seam_le_44"),
                H("Each listed signed rank-four filling supplies at most 44 edges"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The certificate lists 290 signed rank-four fillings in binary mask coordinates. "
                    + "For every listed filling, Lean computes the three admissible threshold "
                    + "cardinalities using the exterior edge signs and verifies their capacity bound. "
                    + "The theorem applies this bound to each coherent selection of 21 rank-five "
                    + "sites. The centered order-102 branch with b=19 requires 45 such edges. "
                    + "The research record proves coverage of the roster by the signed coordinate "
                    + "action and supplies the independent enumeration certificates."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("rank-interface-weighted-degree-capacity"),
                DeclarationHandle.Create(Module + ".weighted_degree_le_upper_supply"),
                H("Prescribed lower degrees cannot exceed the weighted upper supply"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Assign an integer weight to each occupied lower site and score each eligible upper "
                    + "site by the sum of its incident lower weights. Double counting expresses the "
                    + "weighted sum of required degrees as the total score of the selected sites. "
                    + "Subtracting the same threshold per selected site bounds this total by the "
                    + "threshold contribution plus all positive excesses across the eligible sites."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("centered-b23-weighted-degree-exclusion"),
                DeclarationHandle.Create(Module + ".no_listed_centered_b23_tetrahedral_selection"),
                H("The twelve listed tetrahedral fillings cannot realize the required degrees"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The tetrahedral endpoint of the conditional centered order-102 model has twelve "
                    + "listed b=23 fillings at ordinary capacity 57. Each uses a mask certificate with "
                    + "integer vertex weights and threshold one. The residual degree is two at each "
                    + "touching site and three elsewhere. The kernel verifies a strict weighted "
                    + "deficit for each filling with a 25-site upper selection. The signed coordinate "
                    + "action and the exhaustive filling count are supplied by the research enumeration."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "https://github.com/the-omega-institute/trureturing-requests/issues/1924#issuecomment-7607217204")),
            Paragraph(Text(
                "https://github.com/the-omega-institute/trureturing-requests/issues/1924#issuecomment-7605806225"))),
        []));
}
