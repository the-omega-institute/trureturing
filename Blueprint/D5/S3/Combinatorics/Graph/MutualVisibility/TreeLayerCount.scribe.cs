using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MutualVisibility;

internal sealed class TreeLayerCountDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MutualVisibility/TreeLayerCount.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphInvariants/fresanfigueroa2026mutualvisibility");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A binomial generating polynomial gives the number of connected components in every fixed-cardinality mutual-visibility layer of a finite tree.",
        H("Counting tree visibility layer components"),
        Blocks(
            Describe.Lean(DescribeId.Create("layer-component-count-eq-coeff"),
                DeclarationHandle.Create(Prefix + "layer_component_count_eq_coeff"),
                H("The component-count coefficient"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every finite nonempty simple tree H and every natural k, the number of actual connected components of Layer H k equals the coefficient of degree k in smallLayerPolynomial plus corePolynomial H. The layer uses the original mutual-visibility model and host-edge token slides. The count includes isolated configurations and is zero for an empty layer.")),
                    Paragraph(Text("For each nonempty connected induced core K, let m be the number of outside neighbors of a core vertex and d its degree in K. Sum the monomials with degree j and coefficient choose(m, j) from j = 3 − d when d is at most one, or j = 0 otherwise, through j = m. A factor with no eligible j is zero. Multiply these factors over the vertices of K and sum over K.")),
                    Paragraph(Text("The local factors enumerate subsets of outside neighbors by size. Their choices are independent because an outside region has a unique attachment edge. The equivalence with actual components identifies the coefficient at k at least three with the number of components. The small-layer polynomial is 1 + X with an additional X² when the tree has at least two vertices. The core polynomial contributes zero at degrees zero, one and two."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("fresan-figueroa-goldfeder-lozano-2026-tree-layer-component-count"),
                    ResolutionKind.Proved)),
            Paragraph(Text("Section 7 of the cited paper asks for a closed formula for this count. Section 2 gives the visibility and move definitions. Theorem 5.5 gives the product decomposition for the component of a supplied configuration. The formula counts the components by enumerating their cores and qualifying attachments.")))));
}
