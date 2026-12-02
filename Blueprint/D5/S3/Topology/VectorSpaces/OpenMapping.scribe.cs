using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.VectorSpaces;

internal sealed class OpenMappingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Open mapping from complete first-countable groups and topological vector spaces.",
        H("Complete first-countable open mapping"),
        Blocks(
            Describe.Lean(DescribeId.Create("closure-neighborhood-lifting"),
                DeclarationHandle.Create("D5/S3/Topology/VectorSpaces/OpenMapping.is_open_map_of_closure_image_mem_nhds_zero"),
                H("From approximate images to exact neighborhood lifting"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Topology/mccorvie2026openmapping")),
                Blocks(
                    Paragraph(Text("For arbitrary universes v and w, let G:Type v be an additive commutative group with a uniform space structure, IsUniformAddGroup G, CompleteSpace G and FirstCountableTopology G. Let H:Type w be an additive commutative group with a topological space structure, IsTopologicalAddGroup H, FirstCountableTopology H and T2Space H. For every additive homomorphism f:G→H, assume f is continuous and, for every subset U of G belonging to the neighborhood filter of zero, the closure of f(U) belongs to the neighborhood filter of zero in H. Then f is an open map: the image of every open subset of G is open in H.")),
                    Paragraph(Text("Choose decreasing neighborhood bases at zero. For any target point in a sufficiently small image closure, choose successive source corrections whose target errors shrink in the target basis. The additive source basis bounds every tail difference, so the partial sums are Cauchy. Completeness provides a limit in a controlled closure of the source neighborhood. Continuity and uniqueness of limits in H identify its image with the prescribed target point. The zero-neighborhood criterion then gives openness."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("nonmeagre-linear-range"),
                DeclarationHandle.Create("D5/S3/Topology/VectorSpaces/OpenMapping.is_open_map_of_not_is_meagre_range"),
                H("A nonmeagre linear range forces openness"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Topology/mccorvie2026openmapping")),
                Blocks(
                    Paragraph(Text("For arbitrary and independent universes u, v and w, let k:Type u be a nontrivially normed field. Let G:Type v have AddCommGroup G, Module k G, UniformSpace G, IsUniformAddGroup G, CompleteSpace G, FirstCountableTopology G and ContinuousSMul k G. Let H:Type w have AddCommGroup H, Module k H, TopologicalSpace H, IsTopologicalAddGroup H, FirstCountableTopology H, T2Space H and ContinuousSMul k H. For every continuous k-linear map f:G→H, if its range is not meagre in H, then f is an open map.")),
                    Paragraph(Text("Given a source zero-neighborhood U, choose a smaller neighborhood V with V−V contained in U. A nonzero scalar of norm less than one has powers tending to zero. Thus countably many inverse dilations of f(V) cover the range of f. If f(V) were nowhere dense, these homeomorphic dilations would make the range meagre. Consequently the closure of f(V) has nonempty interior. Subtracting an interior point from this closure gives a zero-neighborhood contained in the closure of f(U). The additive-group lifting theorem supplies openness."))),
                DescribeRole.Theorem),
            Paragraph(Text("The target needs no completeness, norm, local convexity, separability or BaireSpace assumption. The source need not be Hausdorff, the map need not be assumed surjective, and neither vector space is assumed nontrivial. Nonmeagreness is measured in the full target H. Completeness is used for the correction sequence, first countability for the two sequential neighborhood bases, and the target Hausdorff condition for uniqueness of the image limit. The scalar norm provides contracting dilations; no vector norm is used.")),
            Paragraph(Text("These two results retain the general statements and proof constructions of the cited software source. They assert mathematical openness under their explicit hypotheses and make no claim of literature novelty or of an external open-problem resolution.")))));
}
