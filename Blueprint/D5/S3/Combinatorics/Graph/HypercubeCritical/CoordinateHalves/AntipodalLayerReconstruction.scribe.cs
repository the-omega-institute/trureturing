using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves;

internal sealed class AntipodalLayerReconstructionDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Combinatorics/Graph/HypercubeCritical/CoordinateHalves/AntipodalLayerReconstruction";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Antipodal layer reconstruction in characteristic two",
        H("Antipodal layer reconstruction in characteristic two"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("crown-equations-reconstruction"),
                DeclarationHandle.Create(Module + ".crown_equations_iff_reconstruct"),
                H("Reconstruct the second shore from the first"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Index the paired layers by an even finite set. Let B be an additive involution on a group of exponent two. The crown equations say that applying B to a layer gives the sum of the opposite layers other than its antipode.")),
                    Paragraph(Text("If z is the sum of the first-shore words, the equations hold exactly when bᵢ = B(aᵢ + z) for every pair. The sum of the second-shore words is B(z) because the even number of copies of z cancels."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("complementary-layer-differences"),
                DeclarationHandle.Create(Module + ".complementary_layer_differences"),
                H("Pair differences in the local graph"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("With four pairs, the first two pairs have difference (d, B(d)), where d = a₀ + a₁. The remaining two have difference (z + d, B(z + d)). The total first-shore sum z therefore relates both differences.")),
                    Paragraph(Text("In the nine-cube application, three fixed axes index the layers. Each even vertex of the three-cube is adjacent to every odd vertex except its antipode. On the other six coordinates, B is the identity plus binary cube adjacency. In the equal-cost case, each difference has weight at most the sum of the weights of its two constituent pairs. One can require both differences to occur in the short local code before reconstructing compatible layer pairs."))),
                DescribeRole.Theorem)
        ), []));
}
