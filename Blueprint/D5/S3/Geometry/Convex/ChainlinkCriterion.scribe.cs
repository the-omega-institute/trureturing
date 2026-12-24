using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Convex;

internal sealed class ChainlinkCriterionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Convex/ChainlinkCriterion";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/kantarcioguzozelravichandran2022chainlink");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A full-cycle bound and consecutive block bounds characterize feasibility and yield the least point.",
        H("Chainlink polytope feasibility and the least point"),
        Blocks(
            Describe.Lean(DescribeId.Create("chainlink-polytope"),
                DeclarationHandle.Create(Module + ".polytope"),
                H("Cyclic box and link constraints"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Let s be positive, let a be a real capacity at each index in Fin s, "
                    + "and let ℓ be a single real link parameter. The polytope consists of the real vectors x "
                    + "with 0 ≤ xᵢ ≤ aᵢ and xᵢ − xᵢ₊₁ ≤ aᵢ − ℓ for every cyclic index i. This extends "
                    + "Definition 3.1, which uses a composition with positive integer parts and ℓ ≥ 0. "
                    + "The paper's coordinate j corresponds to j − 1 in Fin s, and its composition sum "
                    + "is recovered by summing the parts."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("chainlink-path-maximum"),
                DeclarationHandle.Create(Module + ".leastPoint"),
                H("Maximum of path weights ending at each coordinate"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Start with weight zero for the empty path. For k links ending at i, "
                    + "add the increments ℓ − aⱼ along the links starting at i − k through i − 1 in cyclic order. "
                    + "At each i take the maximum of these weights over 0 ≤ k < s."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("chainlink-nonempty-iff"),
                DeclarationHandle.Create(Module + ".nonempty_iff"),
                H("Exact nonemptiness criterion"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The full polytope is nonempty exactly when sℓ is at most the sum of all "
                        + "capacities and, for every index i and every 0 ≤ k < s, kℓ is at most the sum "
                        + "of the k + 1 consecutive capacities ending at i. This answers the question after "
                        + "Lemma 6.1. The k = 0 bounds enforce aᵢ ≥ 0 and hold automatically for a composition. "
                        + "When s = 1 the link is a self-loop, and the criterion becomes 0 ≤ a₀ and ℓ ≤ a₀.")),
                    Paragraph(Text("Sum the link inequalities around the ring to obtain the full-cycle bound. "
                        + "Along each path, propagate the lower bound zero to obtain a lower bound at its endpoint. "
                        + "Comparing with the endpoint capacity gives the block bound. Conversely, the block bounds "
                        + "put the path maximum below each capacity. Extend a maximizing path by one link to "
                        + "verify the successor inequality. In the full-cycle case, its weight is nonpositive "
                        + "by the cycle bound and is bounded above by the empty-path weight."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("chainlink-least-point"),
                DeclarationHandle.Create(Module + ".isLeast_leastPoint"),
                H("Coordinatewise least feasible point"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Every feasible vector bounds every path weight from above at its "
                    + "endpoint. The path maximum is feasible by the same block and cycle bounds, so it is "
                    + "coordinatewise below every feasible vector. When s = 1, its only term is the empty "
                    + "path and the least feasible point is zero."))),
                DescribeRole.Theorem))));
}
