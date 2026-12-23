using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.AffineWalsh;

internal sealed class DenseRealExtensionDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Quantum/Algebra/AffineWalsh/DenseRealExtension";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One rational plane rotation and the invertible affine action generate a dense real subgroup.",
        H("Dense real rotation generation on the affine cell"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("rational-rotation-affine-generates-dense"),
                DeclarationHandle.Create(Gid + ".rational_rotation_affine_generates_dense"),
                H("One rational rotation suffices for real special orthogonal density"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The states are the threefold product of the four-element field. "
                        + "Use its standard computational basis. An invertible coordinatewise affine "
                        + "operator sends the basis vector at x to the one at a·x+b, with all three "
                        + "multipliers nonzero. The digit table realizes the quadratic field with "
                        + "u²=u+1 over the two-element field. Each axis permutation has sign ±1. "
                        + "The product representation repeats each factor on sixteen fibers, "
                        + "so the determinant of each spatial permutation is one.")),
                    Paragraph(Text(
                        "Adjoin a matrix that acts on the ordered pair of basis vectors at (0,0,0) "
                        + "and (1,1,1) by the two-dimensional rotation with cosine 3/5 and sine 4/5. "
                        + "It acts as the identity on every other coordinate. The block is rational, "
                        + "orthogonal and has determinant one. Niven's theorem rules out a rational "
                        + "angle divided by π for this cosine. The density of irrational circle "
                        + "rotations puts the whole coordinate rotation circle in the closure of its powers.")),
                    Paragraph(Text(
                        "If x and y differ on all three axes, the affine permutation with translation x "
                        + "and multipliers y−x carries the ordered pair of seed coordinates to x and y. "
                        + "Conjugation transfers the rotation circle to that plane. For arbitrary "
                        + "distinct x and y, choose a third state whose coordinate on each axis differs "
                        + "from both input coordinates. A quarter-turn in the first available plane "
                        + "transfers the second available circle to the plane on x and y.")),
                    Paragraph(Text(
                        "The coordinate plane rotations generate the real special orthogonal group. "
                        + "Rotations on pairs of rows eliminate entries of a unit column. A half-turn "
                        + "corrects a negative pivot when the remaining dimension is at least two. "
                        + "Orthogonality fixes the corresponding row once the column is fixed. "
                        + "The complementary block has determinant one, so the argument continues on "
                        + "that block. Dimensions zero and one contribute only the identity.")),
                    Paragraph(Text(
                        "Density uses the entrywise real topology on the special orthogonal group "
                        + "in this fixed representation. With the identity addition all operators remain in the "
                        + "finite closed permutation subgroup. The rational rotation's diagonal "
                        + "entry 3/5 excludes it from this subgroup, so the identity extension has "
                        + "proper closure. Group words use multiplication and inversion. The conclusion places no condition on complex phase extensions, "
                        + "a physical realization, or an intrinsic law for amplitude evolution."))),
                DescribeRole.Theorem))));
}
