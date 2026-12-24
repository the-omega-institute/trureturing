using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid;

internal sealed class PhylogeneticTreeModelDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/TreeModel";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/grinbergliber2026phylogenetic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Selected leaves, edge concavity, phylogenetic score and graded recursive matrices.", "evidence-not-specified-by-formal-manifest"),
        H("Selected leaves, edge concavity, phylogenetic score and graded recursive matrices"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("phylogenetic-treemodel-tree"),
                DeclarationHandle.Create(Module + ".Tree"), H("Selected leaves and ordered children"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A finite rooted tree has a Boolean at each leaf and a finite indexed family of children at each internal vertex. Each child edge has a score function on natural counts. The number of selected descendant leaves is the recursively computed size."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("phylogenetic-treemodel-size"),
                DeclarationHandle.Create(Module + ".size"), H("Selected descendant count"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The size is one or zero at a selected or unselected leaf, and the sum of the child sizes at a node."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("phylogenetic-treemodel-concave"),
                DeclarationHandle.Create(Module + ".Concave"), H("Discrete edge concavity"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At each edge the successive differences of the original edge values, indexed by the selected descendant count, are nondecreasing. Concavity is required recursively at the children."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("phylogenetic-treemodel-score"),
                DeclarationHandle.Create(Module + ".score"), H("The original score"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The contribution of an edge is its function evaluated at the number of chosen descendant leaves. Summing recursively adds each edge contribution once, including edges with no selected descendants."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("phylogenetic-treemodel-exponent"),
                DeclarationHandle.Create(Module + ".exponent"), H("The normalized exponent"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Each edge contributes its value at zero minus its value at the chosen descendant count."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("phylogenetic-treemodel-exponent-eq-score-empty-sub-score"),
                DeclarationHandle.Create(Module + ".exponent_eq_score_empty_sub_score"), H("Score and exponent correspondence"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every subset of selected leaves the exponent equals the score of the empty set minus the original score of that subset. Structural induction expands the sums over children, uses the empty child intersection and subtracts the corresponding edge terms. Hence minimizing the exponent is exactly maximizing the score."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phylogenetic-treemodel-matrix"),
                DeclarationHandle.Create(Module + ".matrix"), H("The generic recursive matrix"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At a leaf the matrix is the identity of size zero or one. At a node, multiply a fresh generic square matrix by the block diagonal of child matrices whose rows are scaled by the corresponding edge differences as group-algebra monomials. Variables of distinct vertices are disjoint."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("phylogenetic-treemodel-minorleadingcoefficients"),
                DeclarationHandle.Create(Module + ".MinorLeadingCoefficients"), H("The strengthened recursive minor property"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every equally sized ordered row and column choice, the determinant has zero coefficients below the column exponent, a monomial of coefficient one in its coefficient at that exponent, and degree at most one in each matrix variable at that exponent."))),
                DescribeRole.Definition))));
}
