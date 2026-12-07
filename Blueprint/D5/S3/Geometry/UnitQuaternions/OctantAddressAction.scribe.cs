using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class OctantAddressActionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/OctantAddressAction.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "At positive even depths, every coordinate permutation can respect arrow composition up to reversal.",
        H("Geometric coordinates and matrix-unit addresses"),
        Blocks(
            Paragraph(Text("The initial face has one vertex at each of the three coordinate axes. "
                + "A face chart labels its vertices with the inherited coordinate labels. Each "
                + "address records a central choice or one of three corner choices at every "
                + "step. To assign matrix-unit addresses is to identify the depth-L faces with "
                + "the arrows of the pair groupoid on 2^L objects.")),
            Describe.Lean(
                DescribeId.Create("octant-labeled-production-split"),
                DeclarationHandle.Create(Module + "chart_split"),
                H("The geometric split with inherited labels"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At each corner keep the retained vertex label. Give the "
                    + "midpoint of an adjacent edge the label of its other endpoint. In the "
                    + "center give each midpoint the missing vertex label. These charts have "
                    + "the same vertices as the three original corner children and the original "
                    + "central child. The central vertex list uses a cyclic shift to match "
                    + "the order in the original split."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("octant-geometric-letterwise-action"),
                DeclarationHandle.Create(Module + "mesh_coordinates_natural"),
                H("Coordinate action on all depth addresses"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every depth and coordinate permutation, replacing "
                    + "each corner letter by its image and retaining each central letter "
                    + "gives the face with both the axes and the inherited labels permuted. "
                    + "Permuting coordinates commutes with edge sums. In the center the "
                    + "two summands may exchange order, and at a corner the retained "
                    + "vertex is carried to the corresponding retained vertex."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("octant-address-depth-parity"),
                DeclarationHandle.Create(Module + "depth_parity"),
                H("The exact even-depth criterion"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("At positive depth L, there is an addressing in which "
                        + "every coordinate permutation preserves or reverses arrow "
                        + "composition if and only if L is even. Composable arrows "
                        + "(i,j) and (j,k) have composite (i,k). Comparing their "
                        + "images with the identities at their ends shows that a "
                        + "composition-preserving permutation relabels both objects "
                        + "by the same permutation. In the reversing case it also "
                        + "swaps the endpoints.")),
                    Paragraph(Text("An order-three rotation cannot reverse composition, "
                        + "since its cube acts as the identity and the object set has "
                        + "at least two elements. It fixes just the all-center word. "
                        + "Consequently the number of objects is one modulo three, "
                        + "which forces L to be even. For even L, split the word "
                        + "into two equal halves and apply the two-digit encoder to "
                        + "corresponding positions. Collect the first and second "
                        + "outputs into the two endpoint strings."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("octant-at-most-one-odd-symmetry"),
                DeclarationHandle.Create(Module + "odd_subgroups"),
                H("Compatible subgroups at odd depth"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At odd depth a compatible subgroup contains at "
                    + "most one nonidentity permutation. A subgroup of the three-label "
                    + "permutation group with two distinct nonidentity elements also "
                    + "contains the cyclic rotation, which violates the odd-depth condition. "
                    + "The square of a nonidentity element must be the identity, so that "
                    + "element is a reflection."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("octant-depth-three-fixed-counts"),
                DeclarationHandle.Create(Module + "depth_three_fixed_counts"),
                H("The depth-three fixed-point obstruction"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The three-cycle fixes one of the sixty-four "
                    + "address words. An object permutation of order dividing "
                    + "three on eight objects fixes at least two of them, since the "
                    + "other objects lie in three-cycles. It therefore fixes at "
                    + "least four arrows when applied to both endpoints."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("octant-literal-transpose-realization"),
                DeclarationHandle.Create(Module + "mirror_transpose"),
                H("One mirror as literal transpose"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every reflection and every depth L there is "
                    + "an addressing in which that reflection exactly exchanges the two "
                    + "endpoints. Each reflection fixes two digit values, so its action "
                    + "fixes 2^L words. Literal transpose fixes the same number of "
                    + "diagonal arrows. All remaining words and arrows occur in "
                    + "two-element orbits, giving a bijection intertwining the actions."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("octant-prescribed-transpose-no-extension"),
                DeclarationHandle.Create(Module + "no_extension_of_transpose"),
                H("A designated literal transpose rules out the full group"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At every positive depth, any addressing that "
                    + "makes a designated reflection a literal endpoint exchange "
                    + "cannot also make every coordinate permutation respect or reverse "
                    + "arrow composition. The literal exchange commutes with any "
                    + "common relabeling of the endpoints, including one followed by "
                    + "another exchange. A reflection and the cyclic rotation act "
                    + "in different orders on a suitable constant corner word."))),
                DescribeRole.Theorem))));
}
