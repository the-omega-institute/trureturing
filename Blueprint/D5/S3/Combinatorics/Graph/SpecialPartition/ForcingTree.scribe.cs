using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.SpecialPartition;

internal sealed class ForcingTreeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/SpecialPartition/ForcingTree.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A tree whose branch parts force distance bounds",
        H("Forcing trees"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("forcing-tree-vertex"),
                DeclarationHandle.Create(Prefix + "Vertex"),
                H("Tree vertices"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Vertices are the ell + 1 stem positions and, for each branch index, b path vertices "
                        + "and r extra leaves."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("stem"),
                DeclarationHandle.Create(Prefix + "stem"),
                H("Stem vertices"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "stem embeds each stem index as a tree vertex."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("tree"),
                DeclarationHandle.Create(Prefix + "tree"),
                H("Forcing-tree graph"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The stem is a path of length ell. All branches start at its last vertex and run "
                        + "through b path vertices each. The extra leaves attach to the penultimate path "
                        + "vertex."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("root"),
                DeclarationHandle.Create(Prefix + "root"),
                H("Tree root"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "root is the first stem position."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("tip"),
                DeclarationHandle.Create(Prefix + "tip"),
                H("Branch tips"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For b ≥ 2, the tip is the last path vertex of the indexed branch."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("stem-upper"),
                DeclarationHandle.Create(Prefix + "stem_upper"),
                H("Stem walk bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For i ≤ j, the consecutive stem walk bounds extended distance by j − i."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("tip-root-exact"),
                DeclarationHandle.Create(Prefix + "tip_root_exact"),
                H("Exact tip-to-root distance"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For b ≥ 2, every tip is at extended distance ell + b from the root. The path "
                        + "through the junction gives the upper bound and the tip distance labels give the "
                        + "lower bound."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("tips-exact"),
                DeclarationHandle.Create(Prefix + "tips_exact"),
                H("Exact distance between distinct tips"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For b ≥ 2, tips of distinct branches are at extended distance 2b. The walk through "
                        + "the junction attains the lower bound from the distance labels."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("part-index"),
                DeclarationHandle.Create(Prefix + "partIndex"),
                H("Part index"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "partIndex assigns every tree vertex to its stem branch."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("part"),
                DeclarationHandle.Create(Prefix + "part"),
                H("Tree parts"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "part collects the stem position and its complete branch."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mem-part"),
                DeclarationHandle.Create(Prefix + "mem_part"),
                H("Part membership"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "A vertex belongs to part j exactly when its part index is j."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("part-size"),
                DeclarationHandle.Create(Prefix + "part_size"),
                H("Part cardinality"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "A part has one stem vertex, b branch path vertices and r extra leaves. If 1 + b ≤ k "
                        + "and r = k − b − 1, its size is k."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("part-diameter"),
                DeclarationHandle.Create(Prefix + "part_diameter"),
                H("Part diameter"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For b ≥ 2, any two vertices of a part have ambient extended distance at most ell + "
                        + "b. Paths from its stem vertex to branch vertices pass through the common junction."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("forcing-tree-order"),
                DeclarationHandle.Create(Prefix + "order"),
                H("Tree order"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For 1 + b ≤ k and r = k − b − 1, the ell + 1 parts of size k give total order (ell "
                        + "+ 1)k."))),
                DescribeRole.Theorem))));
}
