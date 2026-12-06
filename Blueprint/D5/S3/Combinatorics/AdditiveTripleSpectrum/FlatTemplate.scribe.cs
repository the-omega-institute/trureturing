using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AdditiveTripleSpectrum;

internal sealed class FlatTemplateDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/AdditiveTripleSpectrum/FlatTemplate";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Fixed coordinate templates classify disjoint unions of affine flats by their injective linear images up to translation.",
            "evidence-not-specified-by-formal-manifest",
            Anchor.ParseCanonical("mathlib/module/Mathlib.LinearAlgebra.Dimension.Constructions")),
        H("A coordinate template for disjoint affine flats"),
        Blocks(
            Node("offset-index", "TemplateOffsetIndex", "Offset coordinate indices", DescribeRole.Definition,
                "For ℓ components, the offset coordinates are indexed by the elements of Fin ℓ with nonzero value."),
            Node("template-space", "FlatTemplateSpace", "Template vector space", DescribeRole.Definition,
                "For a dimension list d indexed by Fin ℓ, the space over ZMod 3 has one direction block of dimension d(i) for each component i and one offset coordinate for each nonzero component index."),
            Paragraph(Text("The template dimension is the sum of the d(i) plus ℓ − 1. The dimension of a finite product is additive, and there are ℓ − 1 nonzero indices. When ℓ is zero, both coordinate products have dimension zero and natural subtraction gives ℓ − 1 = 0.")),
            Node("offset", "templateOffset", "Offset of a component", DescribeRole.Definition,
                "The component at index zero uses the zero offset. Every other component uses the unit vector at its own offset coordinate."),
            Node("direction", "templateDirection", "Direction coordinate inclusion", DescribeRole.Definition,
                "The linear inclusion places a direction vector in the block for component i, with all other direction and offset coordinates zero."),
            Node("point", "templatePoint", "Point in a template component", DescribeRole.Definition,
                "Add the offset of component i to the image of a direction vector under its coordinate inclusion."),
            Node("component", "templateFlat", "Template component", DescribeRole.Definition,
                "The i-th template flat is the range of its point map on the direction coordinates."),
            Node("union", "flatTemplate", "Union of template components", DescribeRole.Definition,
                "Take the union of the template flats over Fin ℓ. For ℓ equal to zero this union is empty."),
            Node("disjoint-components", "templateFlat_pairwiseDisjoint", "Pairwise disjoint template flats", DescribeRole.Theorem,
                "Different component indices have different offsets. Every point in a component has that component’s offset coordinates, so the flats are pairwise disjoint."),
            Node("template-cardinality", "ncard_flatTemplate", "Cardinality of the template union", DescribeRole.Theorem,
                "The union has the sum of the 3^d(i) points. Each component has that power of three points because its point map is injective."),
            Node("translated-submodule", "translatedSubmodule", "Affine translate of a direction space", DescribeRole.Definition,
                "For a point a and a submodule U of Fin n → ZMod 3, the translated set consists of a + u for u in U."),
            Node("flat-decomposition", "HasFlatDecomposition", "Disjoint decomposition with prescribed dimensions", DescribeRole.Definition,
                "A set B has this decomposition if there are offsets and direction submodules with the prescribed dimensions d(i), the corresponding translates are pairwise disjoint, and their union equals B."),
            Node("image-characterization", "hasFlatDecomposition_iff", "Characterization by translated linear images", DescribeRole.Theorem,
                "A set B has a disjoint flat decomposition of dimensions d exactly when B is a translate of the image of the template under a linear map to Fin n → ZMod 3 that is injective on the template union. For a nonempty component list, send each direction block to the corresponding direction space using a basis, and each offset vector to the offset difference from component zero. Conversely, injectivity on the union preserves the component dimensions and disjointness."))));

    private static DocumentBlock Node(string id, string name, string title, DescribeRole role, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
