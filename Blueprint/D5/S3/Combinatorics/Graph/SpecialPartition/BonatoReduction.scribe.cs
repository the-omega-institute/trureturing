using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.SpecialPartition;

internal sealed class BonatoReductionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/SpecialPartition/BonatoReduction.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Graph reductions transport triangle factors to special partitions",
        H("Bonato graph reduction"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("branch-length"),
                DeclarationHandle.Create(Prefix + "branchLength"),
                H("Branch length"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The branch length is the natural quotient floor(d/2) plus one."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("stem-length"),
                DeclarationHandle.Create(Prefix + "stemLength"),
                H("Stem length"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The stem length is d minus the branch length in natural arithmetic. For d ≥ 2 these "
                        + "lengths sum to d."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("extra-leaves"),
                DeclarationHandle.Create(Prefix + "extraLeaves"),
                H("Additional leaves per branch"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Each branch receives k − branchLength(d) − 1 extra leaves, using natural "
                        + "subtraction."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("attachment-gadget"),
                DeclarationHandle.Create(Prefix + "Gadget"),
                H("Forcing gadget vertices"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The gadget uses the forcing-tree vertex type with the prescribed stem length, "
                        + "branch length and extra leaf count."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("attachment-vertex"),
                DeclarationHandle.Create(Prefix + "AttachedVertex"),
                H("Attachment reduction vertices"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The attached graph retains the core vertices and adds one copy of the non-root gadget vertices "
                        + "per right-hand core vertex. Each gadget root is identified with its core vertex."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("attachment-graph"),
                DeclarationHandle.Create(Prefix + "attachedGraph"),
                H("Attachment reduction graph"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The reduction graph attaches one forcing tree to each right-hand vertex of the "
                        + "core."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("attachment-old"),
                DeclarationHandle.Create(Prefix + "old"),
                H("Embedding the old vertices"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The old vertex embedding includes the left summand of the core into the attached "
                        + "graph."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("attachment-old-distance"),
                DeclarationHandle.Create(Prefix + "attached_old_distance"),
                H("Old distance in the attachment"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Distances between old vertices remain the distances of the core graph."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("attachment-card-vertex"),
                DeclarationHandle.Create(Prefix + "card_attachedVertex"),
                H("Attachment cardinality"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For k ≥ 3 and d ≤ 2k − 3, each indexed forcing region contributes (stemLength(d) + "
                        + "1)k vertices in addition to the old vertices."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("attachment-good-equal-iff-old"),
                DeclarationHandle.Create(Prefix + "goodEqual_iff_old"),
                H("Attachment partition criterion"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For k ≥ 3 and 2 ≤ d ≤ 2k − 3, tips in each gadget have distance d to its root, "
                        + "distance greater than d to the exterior, and distance greater than d to each other. "
                        + "Their full blocks exhaust the gadgets. The indexed tree parts supply local "
                        + "GoodEqual partitions for the converse."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("attachment-connected"),
                DeclarationHandle.Create(Prefix + "attached_connected"),
                H("Connected attachment"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For d ≥ 2, each gadget vertex can reach its root, so a connected core gives a "
                        + "connected attached graph."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("reduction-base-vertex"),
                DeclarationHandle.Create(Prefix + "BaseVertex"),
                H("Base vertices"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The base vertex type adds k fresh vertices to the clique-padded source vertex type."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("reduction-base"),
                DeclarationHandle.Create(Prefix + "base"),
                H("Base reduction graph"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "base combines clique padding with a fresh clique and bridges for the subdivision "
                        + "reduction."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("reduction-edges"),
                DeclarationHandle.Create(Prefix + "Edges"),
                H("Base edge indices"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The edge indices are increasing adjacent endpoint pairs in a linear order induced "
                        + "from the finite base vertex type."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("reduction-sites"),
                DeclarationHandle.Create(Prefix + "Sites"),
                H("Attachment sites"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "A site specifies a base edge and one of its d − 1 interior positions."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("reduction-vertex"),
                DeclarationHandle.Create(Prefix + "Vertex"),
                H("Reduction vertices"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The reduction vertex type combines the base vertices with one forcing-tree region "
                        + "at each subdivision site."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("reduction-graph"),
                DeclarationHandle.Create(Prefix + "graph"),
                H("Subdivision reduction graph"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "First subdivide every edge of the connected padded base into a chain of length d. "
                        + "Then attach a forcing tree at every interior subdivision vertex."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("reduction-base-card"),
                DeclarationHandle.Create(Prefix + "base_card"),
                H("Base cardinality"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For k ≥ 3 and 3m source vertices, clique padding gives km vertices and connected "
                        + "padding adds k more, for total k(m + 1)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("reduction-card-vertex"),
                DeclarationHandle.Create(Prefix + "card_vertex"),
                H("Reduction cardinality"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For k ≥ 3, 3m source vertices and d ≤ 2k − 3, the order is k(m + 1) plus k times the number "
                        + "of base edges times (d − 1)(stemLength(d) + 1). In particular it "
                        + "is divisible by k."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("reduction-connected"),
                DeclarationHandle.Create(Prefix + "connected"),
                H("Connected reduction graph"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For k ≥ 3 and d ≥ 2, connected padding gives a connected base. Uniform subdivision "
                        + "and rooted attachment preserve its connectedness."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("reduction-old-distance"),
                DeclarationHandle.Create(Prefix + "old_distance"),
                H("Reduction distance"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For d ≥ 2, the extended distance between embedded base vertices equals d times "
                        + "their extended distance in the base. Subdivision gives the scaling and rooted "
                        + "attachment preserves it."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("triangle-iff-special"),
                DeclarationHandle.Create(Prefix + "triangle_iff_special"),
                H("Triangle-to-special equivalence"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For k ≥ 3, 2 ≤ d ≤ 2k − 3 and a source graph of order 3m, a triangle factor exists "
                        + "exactly when the constructed graph is special for k and d. Padding converts "
                        + "triangles to k-cliques. Scaled distances turn base adjacency into the old-block "
                        + "distance criterion, forcing regions handle the interior vertices, and divisibility "
                        + "removes any short block."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("triangle-iff-special-one"),
                DeclarationHandle.Create(Prefix + "triangle_iff_special_one"),
                H("Reduction at distance one"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For k ≥ 3 and a source graph of order 3m, a triangle factor exists exactly when the "
                        + "connected padded base is special for k and d = 1. On the base, distinct vertices "
                        + "are at extended distance at most one exactly when adjacent, and the base order is "
                        + "divisible by k."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("connected-one"),
                DeclarationHandle.Create(Prefix + "connected_one"),
                H("Connected base at distance one"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The padded base is connected for k ≥ 3."))),
                DescribeRole.Theorem))));
}
